/*
 * xhci — USB host controller driver with HID boot keyboard support.
 *
 * Scope: enough of the xHCI spec to bring a keyboard up on a board with
 * no PS/2 port.  One controller, one interrupter, control transfers over
 * the default endpoint, and one interrupt IN endpoint per keyboard.
 *
 * Layout notes:
 *   - Device Context:   slot at 0, EP context for DCI n at stride*n
 *   - Input Context:    ICC at 0, slot at stride, EP for DCI n at stride*(n+1)
 *   - stride is 32 or 64 bytes depending on HCCPARAMS1.CSZ
 *   - DCI: EP0 = 1, EPn OUT = 2n, EPn IN = 2n+1
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */
#include <sel4/sel4.h>
#include <sel4/bootinfo.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "xhci.h"
#include "pci.h"
#include "devmap.h"
#include "iommu.h"
#include <burmalda/vgaconsole.h>
#include "elf_loader.h"

/* ------------------------------------------------------------------ */
/* Debug output                                                        */
/* ------------------------------------------------------------------ */

/* Mirror boot diagnostics to the VGA console as well: the target machine
 * has no COM header, so serial-only output is invisible on real hardware. */
static void put(const char *s)
{
    const char *p = s;
    while (*p != '\0') seL4_DebugPutChar(*p++);
    burmalda_vga_emit(s, (seL4_Word)(p - s));
}

static void put_hex(uint64_t v)
{
    static const char d[] = "0123456789abcdef";
    char buf[17];
    for (int i = 15; i >= 0; i--) buf[15 - i] = d[(v >> (i * 4)) & 0xf];
    buf[16] = '\0';
    put("0x");
    put(buf);
}

static void put_dec(uint32_t v)
{
    char buf[11];
    int i = 10;
    buf[i] = '\0';
    if (v == 0) buf[--i] = '0';
    while (v > 0 && i > 0) { buf[--i] = (char)('0' + (v % 10)); v /= 10; }
    put(&buf[i]);
}

/* ------------------------------------------------------------------ */
/* MMIO window and DMA memory                                          */
/* ------------------------------------------------------------------ */

#define XHCI_VA        0x49000000UL
#define XHCI_MMIO_MAX  (1UL << 20)
#define DMA_VA         0x4A000000UL
#define DMA_MAX_PAGES  512
#define PAGE_SIZE      4096UL

static volatile uint8_t *_mmio;
static seL4_Word         _mmio_len;
static uint32_t          _dma_pages_used;
static seL4_CPtr         _dma_frames[DMA_MAX_PAGES];
static bool              _usb_up;          /* a keyboard is armed */
static bool              _hc_ready;        /* controller works (No-Op passed) */
static bool              _in_enum;         /* enumerating: do not react to port events */
static bool              _kbd_armed;       /* interrupt IN transfer is queued */
static uint8_t           _kbd_port;        /* root port of the active keyboard */
static seL4_BootInfo    *_bi;              /* saved for runtime re-enumeration */

/* Hotplug bookkeeping, indexed by 1-based root port number. */
#define HOTPLUG_POLL_US     100000u        /* scan ports at most 10x/s */
#define HOTPLUG_MAX_FAILS   3u             /* attempts per connect before giving up */
static bool     _port_ccs[256];
static uint8_t  _port_fails[256];
static uint64_t _port_next_try[256];
static bool     _hotplug_due;
static uint64_t _next_hotplug;

static inline uint32_t rd32(seL4_Word off) { return *(volatile uint32_t *)(_mmio + off); }
static inline void wr32(seL4_Word off, uint32_t v) { *(volatile uint32_t *)(_mmio + off) = v; }

/* 64-bit registers are written with a single 64-bit store.  Splitting the
 * value into two 32-bit stores is legal per the spec but some host
 * controllers latch the halves independently, so the second store can
 * clear what the first one set and the register ends up 0 -- which is
 * exactly what the real-hardware log showed for CRCR.  Every 64-bit xHCI
 * register is 8-byte aligned, so the aligned store is always available. */
static inline void wr64(seL4_Word off, uint64_t v)
{
    if ((off & 7u) == 0) {
        *(volatile uint64_t *)(_mmio + off) = v;
        return;
    }
    *(volatile uint32_t *)(_mmio + off)     = (uint32_t)(v & 0xffffffffu);
    *(volatile uint32_t *)(_mmio + off + 4) = (uint32_t)(v >> 32);
}

static inline uint64_t rd64(seL4_Word off)
{
    if ((off & 7u) == 0) return *(volatile uint64_t *)(_mmio + off);
    uint64_t lo = rd32(off);
    uint64_t hi = rd32(off + 4);
    return (hi << 32) | lo;
}

static void mfence(void) { __sync_synchronize(); }
static void spin(uint32_t iters) { for (volatile uint32_t i = 0; i < iters; i++) __asm__ volatile("pause"); }

/* Linux xHCI has real delay/handshake helpers; borrow the same idea here.
 * seL4 publishes the calibrated TSC frequency in MHz in extra bootinfo. */
static uint64_t _tsc_hz;

static inline uint64_t rdtsc(void)
{
    uint32_t lo, hi;
    __asm__ volatile("rdtsc" : "=a"(lo), "=d"(hi));
    return ((uint64_t)hi << 32) | lo;
}

static void udelay(uint32_t us)
{
    uint64_t hz = _tsc_hz ? _tsc_hz : 3000000000ULL;
    uint64_t ticks = ((uint64_t)us * hz) / 1000000ULL;
    if (ticks == 0) ticks = 1;
    uint64_t end = rdtsc() + ticks;
    while (rdtsc() < end) __asm__ volatile("pause");
}

static void xhci_read_tsc(seL4_BootInfo *bi)
{
    seL4_Word base = (seL4_Word)bi + seL4_BootInfoFrameSize;
    seL4_Word end  = base + bi->extraLen;
    for (seL4_Word p = base;
         p + sizeof(seL4_BootInfoHeader) <= end; ) {
        seL4_BootInfoHeader *h = (seL4_BootInfoHeader *)p;
        if (h->len < sizeof(seL4_BootInfoHeader) || p + h->len > end) break;
        if (h->id == SEL4_BOOTINFO_HEADER_X86_TSC_FREQ) {
            uint32_t mhz = *(uint32_t *)(p + sizeof(seL4_BootInfoHeader));
            if (mhz != 0) _tsc_hz = (uint64_t)mhz * 1000000ULL;
        }
        if (h->id == 0) break;
        p += h->len;
    }
}

/* One zeroed, physically contiguous 4 KiB page of DMA memory. */
static void *dma_page(seL4_BootInfo *bi, seL4_Word *out_pa)
{
    if (_dma_pages_used >= DMA_MAX_PAGES) return NULL;

    seL4_CPtr frame = ferrix_retype(bi, seL4_X86_4K, 12);
    if (frame == seL4_CapNull) return NULL;

    /* A seL4 frame cap can only be mapped once.  Keep one cap for the CPU
     * mapping and a copy for the IOMMU mapping. */
    seL4_CPtr dma_frame = ferrix_alloc_slot(bi);
    if (dma_frame == seL4_CapNull) return NULL;
    seL4_Error alias_err = seL4_CNode_Copy(
        seL4_CapInitThreadCNode, dma_frame, seL4_WordBits,
        seL4_CapInitThreadCNode, frame, seL4_WordBits, seL4_AllRights);
    if (alias_err != seL4_NoError) return NULL;

    seL4_Word va = DMA_VA + (seL4_Word)_dma_pages_used * PAGE_SIZE;
    seL4_Error err = elf_root_map_frame(bi, frame, va, seL4_ReadWrite,
                                        seL4_X86_Default_VMAttributes);
    if (err != seL4_NoError) {
        put("xhci: dma map err="); put_hex((uint64_t)err); put("\n");
        return NULL;
    }

    seL4_X86_Page_GetAddress_t ga = seL4_X86_Page_GetAddress(frame);
    if (ga.error != seL4_NoError) {
        put("xhci: dma paddr err="); put_hex((uint64_t)ga.error); put("\n");
        return NULL;
    }
    if (out_pa != NULL) *out_pa = ga.paddr;

    if (ferrix_iommu_ready() && !ferrix_iommu_map_frame(bi, dma_frame, ga.paddr)) {
        put("xhci: IOMMU map failed for "); put_hex(ga.paddr); put("\n");
        /* Without DMA translation the controller cannot work; keep going
         * so the boot log explains why the keyboard is silent. */
        return NULL;
    }

    memset((void *)va, 0, PAGE_SIZE);
    _dma_frames[_dma_pages_used] = dma_frame;
    _dma_pages_used++;
    return (void *)va;
}

/* ------------------------------------------------------------------ */
/* TRBs and rings                                                      */
/* ------------------------------------------------------------------ */

typedef struct { uint32_t d0, d1, d2, d3; } trb_t;

#define TRB_CYCLE   (1u << 0)
#define TRB_IOC     (1u << 5)
#define TRB_IDT     (1u << 6)
#define TRB_DIR_IN  (1u << 16)

#define TRB_TYPE_NORMAL         1
#define TRB_TYPE_SETUP          2
#define TRB_TYPE_DATA           3
#define TRB_TYPE_STATUS         4
#define TRB_TYPE_LINK           6
#define TRB_TYPE_ENABLE_SLOT    9
#define TRB_TYPE_DISABLE_SLOT   10
#define TRB_TYPE_ADDRESS_DEV    11
#define TRB_TYPE_CONFIG_EP      12
#define TRB_TYPE_EVAL_CTX       13
#define TRB_TYPE_NOOP           23
#define TRB_TYPE_TRANSFER_EVT   32
#define TRB_TYPE_CMD_COMPLETE   33
#define TRB_TYPE_PORT_CHANGE    34

#define TRB_MAKE(type)      (((uint32_t)(type)) << 10)
#define TRB_GET_TYPE(d3)    (((d3) >> 10) & 0x3f)
/* Event TRB field layout, same story as the operational registers.
 *
 * xHCI 1.0 (spec, real hardware):
 *   dword2 [31:24] reserved      dword3 [31:24] CC   [23:16] slot id
 * 0.95 draft (what QEMU implements):
 *   dword2 [31:24] CC            dword3 [31:24] slot id
 *
 * A No-Op completes on slot 0 with CC = success, so the two are easy to
 * tell apart at run time: slot 0 in dword3 means the draft layout, CC 1
 * in dword3 means the 1.0 layout.  _evt_cc_in_d2 is resolved by the
 * bootstrap No-Op in init_controller() and everything below follows it. */
static bool _evt_cc_in_d2 = true;

#define TRB_GET_CC(d2, d3)   (_evt_cc_in_d2 ? (((d2) >> 24) & 0xff) \
                                            : (((d3) >> 24) & 0xff))
#define TRB_GET_SLOT(d3)     (_evt_cc_in_d2 ? (((d3) >> 24) & 0xff) \
                                            : (((d3) >> 16) & 0xff))
#define TRB_GET_EP(d3)       (((d3) >> 16) & 0x1f)   /* Transfer Event    */
/* Port Status Change Event carries the port id in dword0 bits 31:24.
 * Confirmed against OpenBSD xhcireg.h (XHCI_TRB_PORTID reads trb_paddr,
 * which is dword0|dword1, shifted by 24), Linux (TRB_TO_PORT_ID on
 * field[0]) and QEMU (ev_trb.parameter = event->ptr, and the event is
 * built as {ER_PORT_STATUS_CHANGE, CC_SUCCESS, portnr << 24}).
 *
 * This used to read dword2, which is reserved and always 0 for this
 * event, so ack_port_event() saw port 0 and returned without clearing
 * the port change bits.  The controller then re-raised the same event
 * until the event ring filled up and every completion stalled -- which
 * is what the hardware log showed. */
#define TRB_GET_PORT(d0)     (((d0) >> 24) & 0xff)

#define RING_TRBS   256

/* Per-endpoint transfer ring. */
typedef struct {
    trb_t    *ring;
    seL4_Word pa;
    uint32_t  enq;
    uint32_t  cycle;
    uint8_t   dci;
} ep_ring_t;

static trb_t     *_cmd_ring;
static seL4_Word  _cmd_ring_pa;
static uint32_t   _cmd_enq;
static uint32_t   _cmd_cycle;

static trb_t     *_evt_ring;
static seL4_Word  _evt_ring_pa;
static uint32_t   _evt_deq;
static uint32_t   _evt_cycle;

static seL4_Word  _erst_pa;
static uint8_t    _slot;   /* forward: used by xfer_wait_ep */

static uint32_t   _max_slots, _max_ports, _ctx_stride;
static seL4_Word  _op_base, _rt_base, _db_base;

#define USBCMD      0x00
#define USBSTS      0x04
#define PORTSC(n)   (0x400 + ((n) - 1) * 0x10)

/* Operational register offsets, taken from struct xhci_op_regs in
 * Linux drivers/usb/host/xhci.h (and identical in the xHCI spec):
 *
 *   0x00 USBCMD    0x04 USBSTS    0x08 PAGESIZE   0x14 DNCTRL
 *   0x18 CRCR      0x30 DCBAAP    0x38 CONFIG     0x400 PORTSC
 *
 * The 64-bit registers sit at 8-byte aligned offsets, which is why there
 * are holes at 0x0C..0x13 and 0x20..0x2F.  An earlier revision of this
 * driver "corrected" these to 0x10/0x18/0x20 -- that was simply wrong,
 * and on real hardware it wrote DCBAAP into CRCR. */
#define OP_CRCR     0x18
#define OP_DCBAAP   0x30
#define OP_CONFIG   0x38

#define USBCMD_RS       (1u << 0)
#define USBCMD_HCRST    (1u << 1)
#define USBCMD_INTE     (1u << 2)
#define USBSTS_HCH      (1u << 0)
#define USBSTS_HSE      (1u << 2)     /* Host System Error, RW1C */
#define USBSTS_EINT     (1u << 3)
#define USBSTS_PCD      (1u << 4)
#define USBSTS_CNR      (1u << 11)

/* Max Scratchpad Buffers lives in HCSPARAMS2 (capability offset 0x08),
 * not in HCCPARAMS1: 5 high bits at 25:21 and 5 low bits at 31:27.
 * Verified against HCS_MAX_SP_HI / HCS_MAX_SP_LO in Linux
 * drivers/usb/host/xhci-caps.h.  A controller that advertises N > 0
 * scratchpads requires DCBAA[0] to point at an array of N page
 * addresses before any command will complete -- which this driver
 * never did, so on such a controller every command timed out. */
#define HCS2_SP_HI(p)   (((p) >> 21) & 0x1f)
#define HCS2_SP_LO(p)   (((p) >> 27) & 0x1f)

#define IMAN        0x20
#define IMOD        0x24
#define ERSTSZ      0x28
#define ERSTBA      0x30
#define ERDP        0x38
#define IMAN_IP     (1u << 0)
#define IMAN_IE     (1u << 1)
#define ERDP_EHB    (1u << 3)

#define PORTSC_CCS      (1u << 0)
#define PORTSC_PED      (1u << 1)
#define PORTSC_PR       (1u << 4)
#define PORTSC_PLS(v)   (((v) >> 5) & 0xf)
#define PORTSC_SPEED(v) (((v) >> 10) & 0xf)
#define PORTSC_PRC      (1u << 21)
#define PORTSC_W1C      0x00FE0000u     /* CSC..CEC */

static void doorbell(uint32_t slot, uint32_t target)
{
    mfence();
    *(volatile uint32_t *)(_mmio + _db_base + slot * 4) = target;
}

static void ack_port_event(const trb_t *ev);   /* forward */
static void disconnect_kbd(void);              /* forward */
static void hotplug_poll(void);                /* forward */

static bool event_poll(trb_t *out)
{
    trb_t *t = &_evt_ring[_evt_deq];
    if ((t->d3 & TRB_CYCLE) != _evt_cycle) return false;

    *out = *t;

    _evt_deq++;
    if (_evt_deq >= RING_TRBS) { _evt_deq = 0; _evt_cycle ^= 1u; }

    uint64_t erdp = (uint64_t)_evt_ring_pa + (uint64_t)_evt_deq * sizeof(trb_t);
    wr64(_rt_base + ERDP, erdp | ERDP_EHB);
    return true;
}

/* Port Status Change Events are re-raised for as long as the change bits
 * of the port stay set.  Discarding the event without clearing them makes
 * the controller queue the same event again, which is exactly what the
 * hardware log showed: six identical events for port 1 piled up while a
 * command was waiting, and a full event ring stops all completions. */
static void drain_events(void)
{
    trb_t ev;
    while (event_poll(&ev)) {
        if (TRB_GET_TYPE(ev.d3) == TRB_TYPE_PORT_CHANGE) ack_port_event(&ev);
    }
}

/* Append a TRB to a transfer ring, handling the wrap Link. */
static void ring_push(ep_ring_t *ep, uint32_t d0, uint32_t d1, uint32_t d2, uint32_t d3)
{
    trb_t *t = &ep->ring[ep->enq];
    t->d0 = d0; t->d1 = d1; t->d2 = d2; t->d3 = d3 | ep->cycle;

    ep->enq++;
    if (ep->enq >= RING_TRBS - 1) {
        trb_t *link = &ep->ring[RING_TRBS - 1];
        link->d0 = (uint32_t)(ep->pa & 0xffffffffu);
        link->d1 = (uint32_t)(ep->pa >> 32);
        link->d2 = 0;
        link->d3 = TRB_MAKE(TRB_TYPE_LINK) | (1u << 1) | ep->cycle;
        ep->enq = 0;
        ep->cycle ^= 1u;
    }
}

static void ring_init(ep_ring_t *ep, void *mem, seL4_Word pa, uint8_t dci)
{
    /* Zero the whole ring: it is reused across hotplug re-enumerations and
     * stale TRBs from a previous device must not carry the current cycle
     * bit. */
    memset(mem, 0, PAGE_SIZE);
    ep->ring  = (trb_t *)mem;
    ep->pa    = pa;
    ep->enq   = 0;
    ep->cycle = 1;
    ep->dci   = dci;

    trb_t *link = &ep->ring[RING_TRBS - 1];
    link->d0 = (uint32_t)(pa & 0xffffffffu);
    link->d1 = (uint32_t)(pa >> 32);
    link->d2 = 0;
    link->d3 = TRB_MAKE(TRB_TYPE_LINK) | (1u << 1);
}

/* ------------------------------------------------------------------ */
/* Command ring                                                        */
/* ------------------------------------------------------------------ */

static void cmd_enqueue(uint32_t d0, uint32_t d1, uint32_t d2, uint32_t d3)
{
    trb_t *t = &_cmd_ring[_cmd_enq];
    t->d0 = d0; t->d1 = d1; t->d2 = d2; t->d3 = d3 | _cmd_cycle;

    _cmd_enq++;
    if (_cmd_enq >= RING_TRBS - 1) {
        trb_t *link = &_cmd_ring[RING_TRBS - 1];
        link->d0 = (uint32_t)(_cmd_ring_pa & 0xffffffffu);
        link->d1 = (uint32_t)(_cmd_ring_pa >> 32);
        link->d2 = 0;
        link->d3 = TRB_MAKE(TRB_TYPE_LINK) | (1u << 1) | _cmd_cycle;
        _cmd_enq = 0;
        _cmd_cycle ^= 1u;
    }
}

/* Timeout in microseconds, converted with the bootinfo TSC frequency.
 * The old fixed spin counts were fine on TCG but too short for real
 * silicon: after a port reset an Intel xHC can need hundreds of ms to
 * accept Enable Slot, so the command event arrived after we gave up. */
static uint64_t us_deadline(uint32_t us)
{
    uint64_t hz = _tsc_hz ? _tsc_hz : 3000000000ULL;
    return rdtsc() + ((uint64_t)us * hz) / 1000000ULL;
}

/* Hard cap for the whole USB bring-up.  A failed enumeration on real
 * hardware must never keep ferrix-init from starting userspace: without
 * this, fsh never appears and the screen just fills with xHCI retries. */
static uint64_t _usb_deadline;

static uint64_t usb_deadline(uint32_t us)
{
    uint64_t d = us_deadline(us);
    return (_usb_deadline != 0 && d > _usb_deadline) ? _usb_deadline : d;
}

/* Dump the command/event ring state when a command does not complete. */
static void dump_xhci_state(const char *why)
{
    uint32_t st = rd32(_op_base + USBSTS);
    put("xhci: "); put(why);
    put(" usbsts="); put_hex(st);
    put(" hch="); put_dec((st & USBSTS_HCH) ? 1 : 0);
    put(" hse="); put_dec((st & USBSTS_HSE) ? 1 : 0);
    put(" usbcmd="); put_hex(rd32(_op_base + USBCMD));
    put(" crcr="); put_hex(rd64(_op_base + OP_CRCR));
    put(" erstsz="); put_hex(rd32(_rt_base + ERSTSZ));
    put(" erdp="); put_hex(rd64(_rt_base + ERDP));
    put(" iman="); put_hex(rd32(_rt_base + IMAN));
    put("\n");

    for (int i = 0; i < 8; i++) {
        trb_t t = _evt_ring[i];
        put("xhci: evt["); put_dec((uint32_t)i); put("]=");
        put_hex(((uint64_t)t.d1 << 32) | t.d0);
        put(" d2="); put_hex(t.d2); put(" d3="); put_hex(t.d3);
        put(" type="); put_dec(TRB_GET_TYPE(t.d3));
        put(" cc="); put_dec(TRB_GET_CC(t.d2, t.d3));
        put(" slot="); put_dec(TRB_GET_SLOT(t.d3));
        if (TRB_GET_TYPE(t.d3) == TRB_TYPE_PORT_CHANGE) {
            put(" port="); put_dec(TRB_GET_PORT(t.d0));
        }
        put("\n");
    }
}

/* Returns completion code (1 = success), or -1 on timeout. */
static int _cmd_events;

/* Submit a command and wait for its Command Completion Event.  Returns 0
 * when the event arrived, -1 on timeout.  The completion code is NOT
 * interpreted here: during bring-up the event layout is still unknown, and
 * the caller needs the raw dwords to work it out. */
static int cmd_wait_event(uint32_t d0, uint32_t d1, uint32_t d2, uint32_t d3,
                          trb_t *out_evt)
{
    uint64_t cmd_pa = (uint64_t)_cmd_ring_pa + (uint64_t)_cmd_enq * sizeof(trb_t);
    uint64_t deadline = usb_deadline(1000000);   /* 1 s */

    _cmd_events = 0;
    cmd_enqueue(d0, d1, d2, d3);
    doorbell(0, 0);

    while (rdtsc() < deadline) {
        trb_t ev;
        if (!event_poll(&ev)) { __asm__ volatile("pause"); continue; }
        if (TRB_GET_TYPE(ev.d3) == TRB_TYPE_PORT_CHANGE) ack_port_event(&ev);
        _cmd_events++;

        if (TRB_GET_TYPE(ev.d3) == TRB_TYPE_CMD_COMPLETE) {
            uint64_t ev_cmd = ((uint64_t)ev.d1 << 32) | (ev.d0 & ~0xFULL);
            if (ev_cmd != (cmd_pa & ~0xFULL)) continue;
            if (out_evt != NULL) *out_evt = ev;
            return 0;
        }
    }
    put("xhci: cmd timeout type="); put_dec(TRB_GET_TYPE(d3));
    put(" events="); put_dec((uint32_t)_cmd_events); put("\n");
    dump_xhci_state("cmd timeout state");
    /* Say *why* the ring stopped answering instead of leaving the reader
     * to decode USBSTS by hand.  A Host System Error is terminal until
     * the controller is reset, and a halted controller with RS=1 means
     * it never started at all. */
    uint32_t st = rd32(_op_base + USBSTS);
    if (st & USBSTS_HSE) {
        put("xhci: controller hit a Host System Error, needs reset\n");
    } else if ((st & USBSTS_HCH) && (rd32(_op_base + USBCMD) & USBCMD_RS)) {
        put("xhci: RS set but controller is still halted\n");
    } else if ((rd32(_op_base + OP_CRCR) & ~0x3fULL) !=
               ((uint64_t)_cmd_ring_pa & ~0x3fULL)) {
        put("xhci: CRCR does not point at our command ring\n");
    }
    return -1;
}

static int cmd_run(uint32_t d0, uint32_t d1, uint32_t d2, uint32_t d3,
                   trb_t *out_evt)
{
    trb_t ev;
    if (cmd_wait_event(d0, d1, d2, d3, &ev) != 0) return -1;
    if (out_evt != NULL) *out_evt = ev;
    return (int)TRB_GET_CC(ev.d2, ev.d3);
}

/* Wait for a Transfer Event belonging to (slot, dci).  Controllers report
 * the TRB that carried IOC, and the ring may have wrapped, so matching on
 * slot/endpoint is more robust than matching an exact TRB address. */
static int xfer_wait_ep(uint8_t dci, trb_t *out_evt)
{
    uint64_t deadline = usb_deadline(1000000);   /* 1 s */

    while (rdtsc() < deadline) {
        trb_t ev;
        if (!event_poll(&ev)) { __asm__ volatile("pause"); continue; }
        if (TRB_GET_TYPE(ev.d3) == TRB_TYPE_PORT_CHANGE) ack_port_event(&ev);

        if (TRB_GET_TYPE(ev.d3) != TRB_TYPE_TRANSFER_EVT) continue;

        /* A Transfer Event carries the Endpoint ID (DCI) in dword3
         * bits 23:16 and the completion code in bits 31:24.  It has no
         * slot id field of its own, and this driver only ever keeps one
         * live slot, so the endpoint id alone identifies the transfer. */
        if (TRB_GET_EP(ev.d3) != dci) continue;

        if (out_evt != NULL) *out_evt = ev;
        return (int)TRB_GET_CC(ev.d2, ev.d3);
    }
    return -1;
}

/* ------------------------------------------------------------------ */
/* Contexts                                                            */
/* ------------------------------------------------------------------ */

static uint8_t *_dcbaa;
static uint8_t *_dev_ctx;       /* device context for our slot */
static seL4_Word _dev_ctx_pa;
static uint8_t *_in_ctx;
static seL4_Word _in_ctx_pa;

static uint8_t  _slot;
static uint8_t  _speed;
static uint16_t _ep0_mps;   /* SuperSpeed EP0 MPS is 512, does not fit u8 */

static inline uint32_t *ctx_dw(uint8_t *ctx, int dword) { return (uint32_t *)(ctx + dword * 4); }

static void slot_ctx_set(uint8_t *base, uint32_t off, uint8_t speed,
                         uint8_t port, uint8_t entries)
{
    uint32_t *c = (uint32_t *)(base + off);
    c[0] = ((uint32_t)speed << 20) | ((uint32_t)(entries & 0x1f) << 27);
    c[1] = ((uint32_t)port << 16);
    c[2] = 0;
    c[3] = 0;
}

static void ep_ctx_set(uint8_t *base, uint32_t off, uint8_t type,
                       uint16_t mps, uint8_t interval, uint64_t deq_pa)
{
    uint32_t *c = (uint32_t *)(base + off);
    c[0] = ((uint32_t)interval << 16);
    c[1] = (3u << 1) | ((uint32_t)(type & 7) << 3) | ((uint32_t)mps << 16);
    c[2] = (uint32_t)(deq_pa & 0xfffffff0u) | 1u;   /* DCS = 1 */
    c[3] = (uint32_t)(deq_pa >> 32);
    c[4] = 8;                                       /* average TRB length */
}

static void in_ctx_clear(void) { memset(_in_ctx, 0, PAGE_SIZE); }

static void in_ctx_add(uint8_t dci)
{
    uint32_t *icc = (uint32_t *)_in_ctx;
    if (dci == 0) icc[1] |= 1u;
    else          icc[1] |= (1u << dci);
}

static uint32_t in_slot_off(void) { return _ctx_stride; }
static uint32_t in_ep_off(uint8_t dci) { return _ctx_stride * ((uint32_t)dci + 1); }
static uint32_t dev_ep_off(uint8_t dci) { return _ctx_stride * (uint32_t)dci; }

static uint8_t dci_of(uint8_t ep_addr)
{
    uint8_t num = ep_addr & 0x0f;
    return (uint8_t)(num * 2 + ((ep_addr & 0x80) ? 1 : 0));
}

/* ------------------------------------------------------------------ */
/* Control transfers                                                   */
/* ------------------------------------------------------------------ */

static uint8_t  *_data_buf;     static seL4_Word _data_pa;
static ep_ring_t _ep0;
static void     *_ep0_mem;      static seL4_Word _ep0_pa;
static void     *_kbd_mem;      static seL4_Word _kbd_pa;

static int ctrl_xfer(uint8_t bmRequestType, uint8_t bRequest,
                     uint16_t wValue, uint16_t wIndex, uint16_t wLength)
{
    /* IDT=1: the eight setup bytes are carried inline in the TRB's
     * parameter dwords, little-endian, in setup-packet order. */
    uint32_t setup_lo = (uint32_t)bmRequestType
                      | ((uint32_t)bRequest << 8)
                      | ((uint32_t)(wValue & 0xff) << 16)
                      | ((uint32_t)(wValue >> 8) << 24);
    uint32_t setup_hi = (uint32_t)(wIndex & 0xff)
                      | ((uint32_t)(wIndex >> 8) << 8)
                      | ((uint32_t)(wLength & 0xff) << 16)
                      | ((uint32_t)(wLength >> 8) << 24);

    bool dir_in = (bmRequestType & 0x80) != 0;

    /* Setup Stage */
    ring_push(&_ep0, setup_lo, setup_hi, 8,
              TRB_MAKE(TRB_TYPE_SETUP) | TRB_IDT);

    /* Data Stage */
    if (wLength != 0) {
        ring_push(&_ep0,
                  (uint32_t)(_data_pa & 0xffffffffu),
                  (uint32_t)(_data_pa >> 32),
                  (uint32_t)wLength,
                  TRB_MAKE(TRB_TYPE_DATA) | (dir_in ? TRB_DIR_IN : 0));
    }

    /* Status Stage: IOC so we get a single completion event.  Direction is
     * the opposite of the data stage. */
    ring_push(&_ep0, 0, 0, 0,
              TRB_MAKE(TRB_TYPE_STATUS) | (dir_in ? 0 : TRB_DIR_IN) | TRB_IOC);

    doorbell(_slot, 1);

    return xfer_wait_ep(1, NULL);
}

/* ------------------------------------------------------------------ */
/* Descriptor access                                                   */
/* ------------------------------------------------------------------ */

static int get_descriptor(uint8_t type, uint8_t index, uint16_t len)
{
    /* Real devices NAK the first request while they finish power-up;
     * one failed control transfer must not abort the whole port. */
    int cc = -1;
    for (int i = 0; i < 3; i++) {
        cc = ctrl_xfer(0x80, 0x06, (uint16_t)((type << 8) | index), 0, len);
        if (cc == 1) break;
        udelay(5000);
    }
    return cc;
}

/* ------------------------------------------------------------------ */
/* Controller bring-up                                                 */
/* ------------------------------------------------------------------ */

/* Timeout is in microseconds. */
static int wait_bits(seL4_Word off, uint32_t mask, bool set, uint32_t timeout_us)
{
    uint64_t deadline = rdtsc() + ((uint64_t)timeout_us *
                                   (_tsc_hz ? _tsc_hz : 3000000000ULL)) / 1000000ULL;
    while (1) {
        if (((rd32(off) & mask) != 0) == set) return 0;
        if (rdtsc() >= deadline) return -1;
        __asm__ volatile("pause");
    }
}

/* Spec 5.4.5: CRCR shall not be modified while the Command Ring is
 * running (CRR = 1).  Firmware can leave the ring running, and while CRR
 * is set every write of ours is dropped silently -- which is exactly the
 * symptom on the B560 box, where DCBAAP and CONFIG accept writes but
 * CRCR reads back as if nothing happened.  So stop the ring explicitly
 * before installing our own pointer. */
static void stop_command_ring(void)
{
    uint64_t v = rd64(_op_base + OP_CRCR);
    if ((v & 0x8u) == 0) return;                 /* CRR already clear */

    wr64(_op_base + OP_CRCR, (v & ~0x3fULL) | 0x2u);   /* CS = Command Stop */
    mfence();
    for (int i = 0; i < 500; i++) {
        if ((rd64(_op_base + OP_CRCR) & 0x8u) == 0) return;
        spin(2000);
    }
    put("xhci: command ring will not stop (crcr=");
    put_hex(rd64(_op_base + OP_CRCR)); put(")\n");
}

static void dump_op_map(void)
{
    for (int row = 0; row < 2; row++) {
        put("xhci: op map");
        for (seL4_Word o = (seL4_Word)(row * 0x20);
             o < (seL4_Word)(row * 0x20) + 0x20; o += 4) {
            put(" "); put_hex(o); put("="); put_hex(rd32(_op_base + o));
        }
        put("\n");
    }
}

/* One line that answers the only question that matters when the ring goes
 * quiet: is the controller halted, has it taken a Host System Error, and
 * where does CRCR actually point. */
static void hc_state(const char *tag)
{
    uint32_t cmd  = rd32(_op_base + USBCMD);
    uint32_t st   = rd32(_op_base + USBSTS);
    uint64_t crcr = rd64(_op_base + OP_CRCR);

    put("xhci: hc "); put(tag);
    put(" usbcmd="); put_hex(cmd);
    put(" usbsts="); put_hex(st);
    put(" hch="); put_dec((st & USBSTS_HCH) ? 1 : 0);
    put(" hse="); put_dec((st & USBSTS_HSE) ? 1 : 0);
    put(" cnr="); put_dec((st & USBSTS_CNR) ? 1 : 0);
    put(" crcr="); put_hex(crcr);
    put(" crr="); put_dec((uint32_t)((crcr >> 3) & 1u));
    put("\n");
}

static bool stop_hc(void)
{
    wr32(_op_base + USBCMD, 0);
    mfence();
    if (wait_bits(_op_base + USBSTS, USBSTS_HCH, true, 100000) != 0) {
        put("xhci: controller will not halt (usbsts=");
        put_hex(rd32(_op_base + USBSTS)); put(")\n");
        return false;
    }
    return true;
}

/* HCRST brings CRCR, DCBAAP and CONFIG back to a writable state.  A
 * controller that firmware handed over in an error state accepts no
 * register writes until it is reset, so this is the recovery path when
 * programming CRCR fails. */
static bool hc_reset(void)
{
    wr32(_op_base + USBCMD, 0);
    mfence();
    wait_bits(_op_base + USBSTS, USBSTS_HCH, true, 100000);

    wr32(_op_base + USBCMD, USBCMD_HCRST);
    udelay(1000);                    /* XHCI_INTEL_HOST quirk */
    if (wait_bits(_op_base + USBCMD, USBCMD_HCRST, false, 1000000) != 0) {
        put("xhci: HCRST will not clear\n");
        return false;
    }
    if (wait_bits(_op_base + USBSTS, USBSTS_CNR, false, 1000000) != 0) {
        put("xhci: controller not ready after HCRST\n");
        return false;
    }
    return true;
}

/* Program CRCR.
 *
 * Returns true when the readback matched, but the caller must NOT treat
 * false as failure.  On the B560 box CRCR reads back as 0 after every
 * write -- 64-bit store, pair of 32-bit stores, with and without a full
 * HCRST -- while DCBAAP and CONFIG in the same register block read back
 * correctly.  Either the write lands and the readback is masked, or the
 * write is dropped; the readback cannot tell the two apart.  The No-Op is
 * the only test that answers it, so program_and_start() starts the
 * controller and runs one regardless of what this returned.
 *
 * Because the readback cannot tell us whether the ring is already running
 * (CRR, bit 3), and the spec says CRCR writes are ignored while it is,
 * always issue Command Stop first. */
static bool program_crcr(uint64_t pa)
{
    uint64_t want = (pa & ~0x3fULL) | 1u;   /* RCS = 1 */
    uint64_t rb;

    wr64(_op_base + OP_CRCR, (rd64(_op_base + OP_CRCR) & ~0x3fULL) | 0x2u);
    mfence();
    udelay(2000);

    wr64(_op_base + OP_CRCR, want);
    mfence();
    udelay(1000);

    rb = rd64(_op_base + OP_CRCR);
    put("xhci: crcr 64-bit want="); put_hex(want);
    put(" got="); put_hex(rb);
    put((rb & ~0x3fULL) == (want & ~0x3fULL) ? " STUCK\n" : " zero\n");
    if ((rb & ~0x3fULL) == (want & ~0x3fULL)) return true;

    /* Second form: two 32-bit stores.  The earlier version of this wrote
     * to _mmio + OP_CRCR and forgot _op_base, so it poked the capability
     * area instead of CRCR and could never have worked. */
    *(volatile uint32_t *)(_mmio + _op_base + OP_CRCR)     =
        (uint32_t)(want & 0xffffffffu);
    *(volatile uint32_t *)(_mmio + _op_base + OP_CRCR + 4) =
        (uint32_t)(want >> 32);
    mfence();
    udelay(1000);

    rb = rd64(_op_base + OP_CRCR);
    put("xhci: crcr 2x32  want="); put_hex(want);
    put(" got="); put_hex(rb);
    put((rb & ~0x3fULL) == (want & ~0x3fULL) ? " STUCK\n" : " zero\n");
    return (rb & ~0x3fULL) == (want & ~0x3fULL);
}

/* DCBAA and CONFIG.  OpenBSD's xhci_config() writes CONFIG first and
 * preserves the reserved upper bits, keeping only MaxSlotsEn in 7:0. */
static void program_ctx(seL4_Word dcbaa_pa)
{
    uint32_t cfg = rd32(_op_base + OP_CONFIG) & ~0xffu;
    wr32(_op_base + OP_CONFIG, cfg | (_max_slots & 0xffu));
    wr64(_op_base + OP_DCBAAP, dcbaa_pa);
    mfence();
}

/* Interrupter 0: event ring segment table and dequeue pointer.
 * HCRST clears all of these, so this has to run again after every reset
 * and not just once in controller_init(). */
static void program_runtime(void)
{
    wr32(_rt_base + ERSTSZ, 1);
    wr64(_rt_base + ERSTBA, _erst_pa);
    wr64(_rt_base + ERDP, (uint64_t)_evt_ring_pa | ERDP_EHB);
    wr32(_rt_base + IMOD, 0);
    /* IE stays off until msi_setup() has installed a handler. */
    wr32(_rt_base + IMAN, IMAN_IP);
    mfence();
}

/* Put the software ring bookkeeping back to what the hardware expects
 * after a reset: cycle bit 1, link TRB at the tail. */
static void cmd_ring_reset_sw(void)
{
    memset(_cmd_ring, 0, PAGE_SIZE);
    _cmd_enq = 0;
    _cmd_cycle = 1;

    trb_t *link = &_cmd_ring[RING_TRBS - 1];
    link->d0 = (uint32_t)(_cmd_ring_pa & 0xffffffffu);
    link->d1 = (uint32_t)(_cmd_ring_pa >> 32);
    link->d2 = 0;
    link->d3 = TRB_MAKE(TRB_TYPE_LINK) | (1u << 1) | 1u;
}

static bool start_hc(void)
{
    wr32(_op_base + USBCMD, USBCMD_RS | USBCMD_INTE);
    mfence();
    if (wait_bits(_op_base + USBSTS, USBSTS_HCH, false, 100000) != 0) {
        put("xhci: controller will not run\n");
        hc_state("run failed");
        return false;
    }
    hc_state("running");
    return true;
}

/* Install the DCBAA, the command ring and MaxSlotsEn, start the
 * controller, and prove it works by round-tripping a No-Op.  A CRCR
 * readback proves nothing on this hardware, so the No-Op is the test. */
static bool program_and_start(seL4_Word dcbaa_pa)
{
    dump_op_map();
    hc_state("before");

    for (int attempt = 0; attempt < 2; attempt++) {
        if (attempt > 0) {
            put("xhci: retrying after a full controller reset\n");
            if (!hc_reset()) return false;
            /* HCRST wipes ERSTSZ/ERSTBA/ERDP along with CRCR, and our
             * command ring still holds the TRB from the failed run. */
            cmd_ring_reset_sw();
            _evt_deq = 0;
            _evt_cycle = 1;
        }

        if (!stop_hc()) return false;
        stop_command_ring();

        /* MaxSlotsEn must be non-zero before the controller starts or
         * every Enable Slot reports no slots available. */
        program_runtime();
        program_ctx(dcbaa_pa);

        /* The readback is reported but not trusted -- see program_crcr. */
        program_crcr((uint64_t)_cmd_ring_pa);
        hc_state("programmed");

        if (!start_hc()) return false;

        trb_t ev;
        if (cmd_wait_event(0, 0, 0, TRB_MAKE(TRB_TYPE_NOOP), &ev) != 0) {
            put("xhci: noop timed out\n");
            hc_state("noop timeout");
            continue;
        }

        /* Resolve the event layout from this very completion.  The spec
         * layout has CC in dword2[31:24] and Slot ID in dword3[31:24];
         * Linux, OpenBSD and QEMU all agree, so it wins whenever both
         * dwords happen to read as 1. */
        uint32_t cc_d3 = (uint32_t)((ev.d3 >> 24) & 0xff);
        uint32_t cc_d2 = (uint32_t)((ev.d2 >> 24) & 0xff);
        if (cc_d2 == 1)      _evt_cc_in_d2 = true;
        else if (cc_d3 == 1) _evt_cc_in_d2 = false;

        put("xhci: noop cc d3="); put_dec(cc_d3);
        put(" d2="); put_dec(cc_d2);
        put(" -> event layout "); put(_evt_cc_in_d2 ? "spec\n" : "draft\n");

        return (_evt_cc_in_d2 ? cc_d2 : cc_d3) == 1;
    }

    put("xhci: ===== command ring unusable after reset =====\n");
    return false;
}

/* Read-only dump of the operational window.
 *
 * The previous version wrote marker values into DCBAAP and CONFIG to find
 * out which offsets were writable.  That destroyed the very state it was
 * trying to diagnose: the controller was left with a zeroed DCBAA and a
 * zeroed MaxSlotsEn, so the next attempt failed for a new reason.  It also
 * "proved" the layout was wrong when the truth was that an earlier pass
 * had written a DCBAA value into CRCR and wedged the controller.  Now that
 * program_crcr() answers the only question that mattered, a plain read is
 * all this needs to be. */
static void probe_op_space(void)
{
    for (seL4_Word o = 0; o < 0x40; o += 0x10) {
        put("xhci: op "); put_hex(o); put(":");
        for (seL4_Word j = 0; j < 0x10; j += 4) {
            put(" "); put_hex(rd32(_op_base + o + j));
        }
        put("\n");
    }
}

static int controller_init(seL4_BootInfo *bi)
{
    /* DCBAA */
    seL4_Word dcbaa_pa;
    void *dcbaa = dma_page(bi, &dcbaa_pa);
    if (dcbaa == NULL) return -1;
    _dcbaa = (uint8_t *)dcbaa;

    /* Command ring */
    _cmd_ring = dma_page(bi, &_cmd_ring_pa);
    if (_cmd_ring == NULL) return -1;
    cmd_ring_reset_sw();

    /* Event ring + ERST */
    _evt_ring = dma_page(bi, &_evt_ring_pa);
    if (_evt_ring == NULL) return -1;
    _evt_deq = 0; _evt_cycle = 1;

    uint8_t *erst = dma_page(bi, &_erst_pa);
    if (erst == NULL) return -1;
    *(uint64_t *)(erst + 0) = (uint64_t)_evt_ring_pa;
    *(uint32_t *)(erst + 8) = RING_TRBS;
    *(uint32_t *)(erst + 12) = 0;

    program_runtime();

    /* Scratchpad buffers.
     *
     * HCSPARAMS2 advertises how many the controller wants.  When that
     * count is non-zero the controller fetches buffer N from the address
     * array whose own address sits in DCBAA[0], and it will not complete
     * a single command without it -- every command just times out with no
     * explanation.  This driver never allocated them, which is a silent
     * total failure on any controller that asks for them. */
    uint32_t hcs2 = rd32(0x08);
    uint32_t nsp  = (HCS2_SP_HI(hcs2) << 5) | HCS2_SP_LO(hcs2);
    put("xhci: hcs2="); put_hex(hcs2);
    put(" scratchpads="); put_dec(nsp); put("\n");
    if (nsp > 0) {
        seL4_Word arr_pa;
        uint64_t *arr = dma_page(bi, &arr_pa);
        if (arr == NULL) { put("xhci: scratchpad array alloc failed\n"); return -1; }
        for (uint32_t i = 0; i < nsp; i++) {
            seL4_Word pg_pa;
            if (dma_page(bi, &pg_pa) == NULL) {
                put("xhci: scratchpad page alloc failed\n");
                return -1;
            }
            arr[i] = (uint64_t)pg_pa;
        }
        *(uint64_t *)_dcbaa = (uint64_t)arr_pa;
        put("xhci: scratchpad array "); put_hex((uint64_t)arr_pa);
        put(" x"); put_dec(nsp); put("\n");
    }

    if (!program_and_start(dcbaa_pa)) {
        probe_op_space();
        put("xhci: command ring unusable on this controller\n");
        return -1;
    }

    put("xhci: cmd ring "); put_hex((uint64_t)_cmd_ring_pa);
    put(" dcbaa "); put_hex((uint64_t)dcbaa_pa);
    put(" slots "); put_dec(_max_slots); put("\n");

    return 0;
}

/* ------------------------------------------------------------------ */
/* Port reset                                                          */
/* ------------------------------------------------------------------ */

/* PORTSC bit categories, from Linux xhci-hub.c.  Crucially PED (bit 1)
 * is RW1CS: writing 1 to it DISABLES the port.  The old code wrote the
 * whole read value back with PED=1 every time it acked change bits, so
 * it disabled the port immediately after a successful reset. */
#define PORTSC_RO   ((1u << 0) | (1u << 3) | (0xfu << 10) | (1u << 30))
#define PORTSC_RWS  ((0xfu << 5) | (1u << 9) | (0x3u << 14) | (0x7u << 25))
#define PORTSC_CHG  (0x7fu << 17)      /* bits 17..23, RW1CS changes */

/* Build a value that leaves the port in the same state when written:
 * preserve RO/RWS bits, ack the change bits, and write 0 to PED/PR
 * (writing 0 to RW1CS/RW1S bits has no effect). */
static uint32_t port_neutral(uint32_t s)
{
    return (s & (PORTSC_RO | PORTSC_RWS)) | (s & PORTSC_CHG);
}

static uint32_t port_ack_changes(uint8_t port, uint32_t s)
{
    uint32_t v = port_neutral(s);
    wr32(_op_base + PORTSC(port), v);
    return v;
}

/* Track connect/disconnect edges and notice when the active keyboard's
 * port goes away.  Called with the freshly read PORTSC value. */
static void port_note_state(uint8_t port, uint32_t st)
{
    if (port == 0 || port > _max_ports) return;
    bool ccs = (st & PORTSC_CCS) != 0;
    bool was = _port_ccs[port];
    _port_ccs[port] = ccs;

    if (ccs && !was) {
        _port_fails[port] = 0;
        _port_next_try[port] = 0;
        _hotplug_due = true;
    } else if (!ccs && was) {
        _port_fails[port] = 0;
        _port_next_try[port] = 0;
        if (_usb_up && port == _kbd_port) disconnect_kbd();
        _hotplug_due = true;
    }
}

/* Port Status Change Event: port id is dword0 bits 31:24. */
static void ack_port_event(const trb_t *ev)
{
    uint8_t port = (uint8_t)TRB_GET_PORT(ev->d0);
    if (port == 0 || port > _max_ports) return;
    uint32_t st = rd32(_op_base + PORTSC(port));
    if (st & PORTSC_CHG) port_ack_changes(port, st);
    /* During enumeration a reset bounces the port through several states;
     * the enumerator already knows about them, so do not queue hotplug
     * work from inside it. */
    if (!_in_enum) port_note_state(port, st);
}

static int port_reset(uint8_t port, uint8_t *out_speed)
{
    uint8_t spd = 0;

    /* hub_port_reset() in Linux retries: after the first reset a USB2
     * device can briefly report PED=1 and then fall back to Polling
     * while it changes speed.  A second reset settles it. */
    for (int attempt = 1; attempt <= 3; attempt++) {
        if (_usb_deadline != 0 && rdtsc() >= _usb_deadline) return -1;
        uint32_t s = rd32(_op_base + PORTSC(port));
        put("xhci: port "); put_dec(port);
        put(" reset attempt "); put_dec((uint32_t)attempt);
        put(" portsc="); put_hex(s); put("\n");
        /* Nothing plugged in: no point waiting or retrying.  The old
         * 200 ms sleep here ran for every disconnected port. */
        if ((s & PORTSC_CCS) == 0) return -1;

        /* Linux xhci_hub_control(): clear stale change bits first, then
         * assert PR.  Never write PR back as 1 when acknowledging PRC. */
        uint32_t v = port_ack_changes(port, s);
        wr32(_op_base + PORTSC(port), v | PORTSC_PR);

        bool pr_done = false;
        uint64_t pr_deadline = usb_deadline(300000);   /* 300 ms */
        while (rdtsc() < pr_deadline) {
            s = rd32(_op_base + PORTSC(port));
            if ((s & PORTSC_PRC) != 0 ||
                ((s & PORTSC_PR) == 0 && PORTSC_SPEED(s) != 0)) {
                pr_done = true;
                spd = (uint8_t)PORTSC_SPEED(s);
                put("xhci: port "); put_dec(port);
                put(" reset done portsc="); put_hex(s);
                put(" speed="); put_dec(spd); put("\n");
                port_ack_changes(port, s);   /* ack PRC, PR stays 0 */
                break;
            }
            __asm__ volatile("pause");
        }
        if (!pr_done) continue;

        /* PRC may latch a little before the controller deasserts PR.
         * Waiting for PED while PR is still 1 always times out. */
        uint64_t pr0_deadline = usb_deadline(100000);   /* 100 ms */
        while ((rd32(_op_base + PORTSC(port)) & PORTSC_PR) != 0 &&
               rdtsc() < pr0_deadline) {
            __asm__ volatile("pause");
        }
        s = rd32(_op_base + PORTSC(port));
        if ((s & PORTSC_PR) != 0) {
            put("xhci: port "); put_dec(port);
            put(" PR stuck, portsc="); put_hex(s); put("\n");
            continue;
        }

        /* After PR the port must be connected AND enabled.  USB3
         * additionally needs link state U0.  Log the first few samples
         * so a hardware failure is diagnosable without a COM port. */
        uint64_t ready_deadline = usb_deadline(500000);   /* 500 ms */
        int disabled_ms = 0;
        int logged = 0;
        bool ready_seen = false;
        while (rdtsc() < ready_deadline) {
            s = rd32(_op_base + PORTSC(port));
            uint8_t cur = (uint8_t)PORTSC_SPEED(s);
            if (cur >= 1 && cur <= 5) spd = cur;
            bool ready = (s & (PORTSC_CCS | PORTSC_PED)) ==
                         (PORTSC_CCS | PORTSC_PED);
            if (ready && (spd < 4 || PORTSC_PLS(s) == 0)) {
                ready_seen = true;
                break;
            }

            if (attempt == 1 && logged++ < 6) {
                put("xhci: port "); put_dec(port);
                put(" sample="); put_dec((uint32_t)logged);
                put(" portsc="); put_hex(s);
                put(" spd="); put_dec(spd); put("\n");
            }

            /* A USB2-only device on a SuperSpeed companion port gets the
             * SS link disabled right after reset. */
            if (spd >= 4 && PORTSC_PLS(s) == 4) {
                if (++disabled_ms > 50) {
                    put("xhci: port "); put_dec(port);
                    put(" link disabled, USB2 companion expected\n");
                    break;
                }
            } else {
                disabled_ms = 0;
            }
            udelay(1000);
        }

        if (ready_seen) {
            /* A USB2 device may chirp at high speed and then fall back to
             * full speed.  Returning at the first PED=1 makes Address
             * Device use the wrong speed/MPS and the keyboard goes dark
             * again.  Let the link settle, then re-read. */
            udelay(20000);   /* 20 ms: let the link settle */
            s = rd32(_op_base + PORTSC(port));
            uint8_t fs = (uint8_t)PORTSC_SPEED(s);
            bool still = (s & (PORTSC_CCS | PORTSC_PED)) ==
                         (PORTSC_CCS | PORTSC_PED);
            if (still && fs >= 1 && fs <= 5 &&
                (fs < 4 || PORTSC_PLS(s) == 0)) {
                spd = fs;
                put("xhci: port "); put_dec(port);
                put(" ready portsc="); put_hex(s);
                put(" speed="); put_dec(spd); put("\n");
                port_ack_changes(port, s);
                *out_speed = spd;
                return 0;
            }
            put("xhci: port "); put_dec(port);
            put(" bounced after reset, portsc="); put_hex(s);
            put(" spd="); put_dec(fs); put("\n");
        }

        put("xhci: port "); put_dec(port);
        put(" not ready after attempt "); put_dec((uint32_t)attempt);
        put(" portsc="); put_hex(s);
        put(" spd="); put_dec(spd); put("\n");
        port_ack_changes(port, rd32(_op_base + PORTSC(port)));
    }
    return -1;
}

/* ------------------------------------------------------------------ */
/* Device enumeration                                                  */
/* ------------------------------------------------------------------ */

#define SPEED_LOW   1
#define SPEED_FULL  2
#define SPEED_HIGH  3
#define SPEED_SUPER 4

static uint16_t ep0_mps_for(uint8_t speed)
{
    switch (speed) {
    case SPEED_LOW:   return 8;
    case SPEED_FULL:  return 8;
    case SPEED_HIGH:  return 64;
    default:          return 512;   /* SuperSpeed / SuperSpeedPlus */
    }
}

static void dump_interfaces(const uint8_t *cfg, uint16_t total)
{
    uint16_t i = 0;
    while (i + 2 <= total) {
        uint8_t len  = cfg[i];
        uint8_t type = cfg[i + 1];
        if (len < 2 || i + len > total) break;
        if (type == 0x04 && len >= 9) {
            put("xhci: iface "); put_dec(cfg[i + 2]);
            put(" cls="); put_dec(cfg[i + 5]);
            put(" sub="); put_dec(cfg[i + 6]);
            put(" proto="); put_dec(cfg[i + 7]); put("\n");
        }
        i = (uint16_t)(i + len);
    }
}

/* Parse a configuration descriptor and locate a HID boot keyboard.
 * Returns the interface number, or -1.  Also reports the interrupt IN
 * endpoint address, max packet size and interval. */
static int find_boot_keyboard(const uint8_t *cfg, uint16_t total,
                              uint8_t *out_ep, uint16_t *out_mps, uint8_t *out_ivl,
                              uint8_t want_proto)
{
    uint16_t i = 0;
    int cur_iface = -1;
    bool cur_is_kbd = false;

    while (i + 2 <= total) {
        uint8_t len  = cfg[i];
        uint8_t type = cfg[i + 1];
        if (len < 2 || i + len > total) break;

        if (type == 0x04 && len >= 9) {              /* INTERFACE */
            cur_iface  = cfg[i + 2];
            uint8_t cls  = cfg[i + 5];
            uint8_t sub  = cfg[i + 6];
            uint8_t prt  = cfg[i + 7];
            cur_is_kbd = (cls == 3 && sub == 1 && prt == want_proto);
            if (cur_is_kbd) {
                /* Endpoints follow in the same interface block. */
            }
        } else if (type == 0x05 && len >= 7 && cur_is_kbd) {   /* ENDPOINT */
            uint8_t addr = cfg[i + 2];
            uint8_t attr = cfg[i + 3] & 0x03;
            uint16_t mps = (uint16_t)(cfg[i + 4] | (cfg[i + 5] << 8)) & 0x7ff;
            uint8_t ivl  = cfg[i + 6];
            if (attr == 3 && (addr & 0x80)) {        /* interrupt IN */
                *out_ep  = addr;
                *out_mps = mps;
                *out_ivl = ivl;
                return cur_iface;
            }
        }
        i = (uint16_t)(i + len);
    }
    return -1;
}

/* ------------------------------------------------------------------ */
/* HID report decoding                                                 */
/* ------------------------------------------------------------------ */

#define KBD_FIFO 32
static volatile uint8_t _kbd_fifo[KBD_FIFO];
static volatile uint32_t _kbd_head, _kbd_tail;

static void kbd_push(uint8_t c)
{
    uint32_t next = (_kbd_head + 1) % KBD_FIFO;
    if (next == _kbd_tail) return;      /* full: drop */
    _kbd_fifo[_kbd_head] = c;
    _kbd_head = next;
}

static int kbd_pop(void)
{
    if (_kbd_tail == _kbd_head) return -1;
    uint8_t c = _kbd_fifo[_kbd_tail];
    _kbd_tail = (_kbd_tail + 1) % KBD_FIFO;
    return c;
}

/* US layout, usage 0x04..0x38. */
static const char _hid_lo[] = {
    /* 0x04 */ 'a','b','c','d','e','f','g','h','i','j','k','l','m',
    /* 0x11 */ 'n','o','p','q','r','s','t','u','v','w','x','y','z',
    /* 0x1e */ '1','2','3','4','5','6','7','8','9','0',
    /* 0x28 */ '\n', 0x1b, '\b', '\t', ' ',
    /* 0x2d */ '-','=','[',']','\\','\\',';','\'','`',',','.','/'
};

static const char _hid_hi[] = {
    'A','B','C','D','E','F','G','H','I','J','K','L','M',
    'N','O','P','Q','R','S','T','U','V','W','X','Y','Z',
    '!','@','#','$','%','^','&','*','(',')',
    '\n', 0x1b, '\b', '\t', ' ',
    '_','+','{','}','|','|',':','"','~','<','>','?'
};

#define HID_LO_FIRST 0x04
#define HID_HI_LAST  0x38

static uint8_t _prev_keys[6];
static uint8_t _prev_mod;

static void hid_report(const uint8_t *r)
{
    uint8_t mod = r[0];
    bool shift = (mod & 0x22) != 0;

    /* Key-press edges only: compare against the previous report. */
    for (int i = 0; i < 6; i++) {
        uint8_t k = r[2 + i];
        if (k == 0) continue;

        bool was_down = false;
        for (int j = 0; j < 6; j++) {
            if (_prev_keys[j] == k) { was_down = true; break; }
        }
        if (was_down) continue;

        if (k >= HID_LO_FIRST && k <= HID_HI_LAST) {
            char c = shift ? _hid_hi[k - HID_LO_FIRST] : _hid_lo[k - HID_LO_FIRST];
            if (c != 0) kbd_push((uint8_t)c);
        }
    }

    for (int i = 0; i < 6; i++) _prev_keys[i] = r[2 + i];
    _prev_mod = mod;
}

/* ------------------------------------------------------------------ */
/* Interrupt IN endpoint                                               */
/* ------------------------------------------------------------------ */

static ep_ring_t _kbd_ep;
static uint8_t  *_kbd_buf;
static seL4_Word _kbd_buf_pa;
static uint16_t  _kbd_mps;
static seL4_CPtr _usb_irq_slot = seL4_CapNull;

/* The active keyboard went away (unplug, port reset, or a failed port
 * check).  Disable its slot so it can be reused on reconnect, drop the
 * pending transfer and forget held keys so a re-plug does not generate
 * phantom key edges. */
static void disconnect_kbd(void)
{
    if (!_usb_up && _slot == 0) return;
    put("xhci: keyboard disconnected (port "); put_dec(_kbd_port); put(")\n");

    bool saved_busy = _in_enum;
    _in_enum = true;
    _usb_up = false;
    _kbd_armed = false;
    _kbd_head = _kbd_tail = 0;
    memset(_prev_keys, 0, sizeof _prev_keys);
    _prev_mod = 0;
    if (_slot != 0) {
        trb_t ev;
        int cc = cmd_run(0, 0, 0,
                         TRB_MAKE(TRB_TYPE_DISABLE_SLOT) |
                         ((uint32_t)_slot << 24), &ev);
        put("xhci: disable slot "); put_dec(_slot);
        put(" cc="); put_dec((uint32_t)cc); put("\n");
    }
    _slot = 0;
    _kbd_port = 0;
    _in_enum = saved_busy;
}

/* Queue one 8-byte boot report transfer. */
static void kbd_arm(void)
{
    ring_push(&_kbd_ep,
              (uint32_t)(_kbd_buf_pa & 0xffffffffu),
              (uint32_t)(_kbd_buf_pa >> 32),
              (uint32_t)_kbd_mps,
              TRB_MAKE(TRB_TYPE_NORMAL) | TRB_IOC);
    mfence();
    doorbell(_slot, _kbd_ep.dci);
    _kbd_armed = true;
}

/* Drain completed transfers and port change events; re-arm.  Also drives
 * hotplug: port scans are throttled to HOTPLUG_POLL_US so this stays
 * cheap on the console poll path (ferrix_usb_trygetchar runs on every
 * character-availability check). */
static void usb_pump(void)
{
    if (!_hc_ready) return;

    trb_t ev;
    while (event_poll(&ev)) {
        uint8_t type = (uint8_t)TRB_GET_TYPE(ev.d3);
        if (type == TRB_TYPE_PORT_CHANGE) {
            ack_port_event(&ev);
            continue;
        }
        if (type != TRB_TYPE_TRANSFER_EVT) continue;
        if (!_usb_up) continue;
        if (TRB_GET_EP(ev.d3) != _kbd_ep.dci) continue;

        int cc = (int)TRB_GET_CC(ev.d2, ev.d3);
        if (cc == 1) {
            hid_report(_kbd_buf);
        } else if (_kbd_port != 0 &&
                   (rd32(_op_base + PORTSC(_kbd_port)) &
                    (PORTSC_CCS | PORTSC_PED)) != (PORTSC_CCS | PORTSC_PED)) {
            disconnect_kbd();
            continue;
        }
        if (_usb_up) kbd_arm();
    }

    if (_hotplug_due || rdtsc() >= _next_hotplug) {
        _next_hotplug = us_deadline(HOTPLUG_POLL_US);
        hotplug_poll();
    }
}

int ferrix_usb_trygetchar(void)
{
    usb_pump();
    return kbd_pop();
}

bool ferrix_usb_ready(void) { return _usb_up; }

/* Program the PCI MSI capability and create the seL4 IRQ handler.
 *
 * seL4 maps GetMSI's last argument (an IRQ index) to vector 0x30 + index;
 * the kernel ignores the handle until VT-d interrupt remapping exists.
 * We use index 0, i.e. vector 0x30, the first user-interrupt vector. */
/* Install the seL4 IRQ handler and unmask xHCI interrupter 0. */
static int msi_bind(const pci_dev_t *dev, seL4_CPtr irq_ctrl,
                    seL4_CPtr notif, seL4_CPtr slot)
{
    seL4_Error e = seL4_IRQControl_GetMSI(irq_ctrl,
                    seL4_CapInitThreadCNode, slot, seL4_WordBits,
                    dev->bus, dev->dev, dev->func,
                    0 /* handle */, 0 /* IRQ index -> vector 0x30 */);
    if (e != seL4_NoError) {
        put("xhci: GetMSI failed "); put_dec((uint64_t)e); put("\n");
        return -1;
    }
    e = seL4_IRQHandler_SetNotification(slot, notif);
    if (e != seL4_NoError) {
        put("xhci: MSI SetNotification failed "); put_dec((uint64_t)e); put("\n");
        return -1;
    }
    seL4_IRQHandler_Ack(slot);
    _usb_irq_slot = slot;

    wr32(_rt_base + IMAN, IMAN_IE);
    return 0;
}

/* Program MSI or MSI-X.  Modern QEMU xHCI only implements MSI-X. */
static int msi_setup(const pci_dev_t *dev, seL4_CPtr irq_ctrl,
                     seL4_CPtr notif, seL4_CPtr slot)
{
    /* Turn off legacy INTx; keep memory decode + bus master. */
    uint16_t cmd = pci_read16(dev->bus, dev->dev, dev->func, 0x04);
    pci_write16(dev->bus, dev->dev, dev->func, 0x04,
                (uint16_t)((cmd & ~(1u << 10)) | 0x6u));

    /* xAPIC delivery to CPU 0, fixed mode, vector 0x30. */
    const uint32_t msg_addr = 0xFEE00000u;
    const uint32_t msg_data = 0x30u;

    uint8_t cap = pci_find_capability(dev->bus, dev->dev, dev->func, 0x05);
    if (cap != 0) {
        uint16_t mc = pci_read16(dev->bus, dev->dev, dev->func, cap + 2);
        pci_write32(dev->bus, dev->dev, dev->func, cap + 4, msg_addr);
        pci_write32(dev->bus, dev->dev, dev->func, cap + 8, 0);
        pci_write16(dev->bus, dev->dev, dev->func, cap + 12, (uint16_t)msg_data);
        pci_write16(dev->bus, dev->dev, dev->func, cap + 2,
                    (uint16_t)((mc & ~0x0007u) | 1u));
        put("xhci: MSI cap="); put_hex(cap); put(" enabled\n");
        return msi_bind(dev, irq_ctrl, notif, slot);
    }

    cap = pci_find_capability(dev->bus, dev->dev, dev->func, 0x11);
    if (cap == 0) {
        put("xhci: no MSI/MSI-X capability, polling only\n");
        return -1;
    }

    uint32_t tbl = pci_read32(dev->bus, dev->dev, dev->func, cap + 4);
    uint32_t bir = tbl & 7u;
    uint32_t off = tbl & ~7u;
    put("xhci: MSI-X cap="); put_hex(cap);
    put(" table bir="); put_dec(bir);
    put(" off="); put_hex(off);
    put("\n");

    /* The table must live in BAR0, which is already mapped at XHCI_VA. */
    if (bir != 0 || off < 0x40 || (uint64_t)off + 16 > _mmio_len) {
        put("xhci: MSI-X table not usable in BAR0\n");
        return -1;
    }

    volatile uint8_t *msix = _mmio + off;
    *(volatile uint32_t *)(msix + 0)  = msg_addr;
    *(volatile uint32_t *)(msix + 4)  = 0;
    *(volatile uint32_t *)(msix + 8)  = msg_data;
    *(volatile uint32_t *)(msix + 12) = 0;   /* vector control: unmasked */

    uint16_t mc = pci_read16(dev->bus, dev->dev, dev->func, cap + 2);
    pci_write16(dev->bus, dev->dev, dev->func, cap + 2,
                (uint16_t)(mc | 0x8000u));  /* MSI-X enable */
    put("xhci: MSI-X enabled (vector 0x30)\n");
    return msi_bind(dev, irq_ctrl, notif, slot);
}

/* ------------------------------------------------------------------ */
/* Init                                                                */
/* ------------------------------------------------------------------ */

static int enumerate_port(seL4_BootInfo *bi, uint8_t port)
{
    trb_t ev;
    int cc;
    _in_enum = true;
    _usb_up = false;
    _kbd_armed = false;
    _kbd_port = 0;
    _slot = 0;
    if (port_reset(port, &_speed) != 0) {
        put("xhci: port reset failed\n");
        goto fail;
    }
    /* The caller owns the overall deadline: the boot scan sets a global
     * cap, hotplug sets a per-attempt cap before calling.  Do not extend
     * it here -- an earlier revision pushed it out to +15 s on every
     * connected port, which is why boot sat waiting on bad ports. */
    put("xhci: port ready for slot, speed="); put_dec(_speed);
    put(" portsc="); put_hex(rd32(_op_base + PORTSC(port)));
    put("\n");

    /* --- Enable Slot ---
     * dword3 bits 4:0 are the Slot Type: 0 = USB2 device, 1 = USB3
     * device.  It describes the DEVICE, not the root port: a USB2
     * keyboard behind a SuperSpeed hub still needs type 0.  The old code
     * put the type in dword1 bits 15:8, which are reserved -- a strict
     * controller answers that TRB with "Invalid" (CC=0). */
    uint32_t slot_type = (_speed >= SPEED_SUPER) ? 1u : 0u;
    uint32_t types[2] = { slot_type, slot_type ^ 1u };
    bool slot_ok = false;
    for (int attempt = 0; attempt < 2; attempt++) {
        put("xhci: enable slot try type="); put_dec(types[attempt]); put("\n");
        cc = cmd_run(0, 0, 0,
                     TRB_MAKE(TRB_TYPE_ENABLE_SLOT) | (types[attempt] & 0x1fu),
                     &ev);
        if (cc == 1) { slot_ok = true; break; }
        put("xhci: enable slot failed cc="); put_dec((uint32_t)cc); put("\n");
        drain_events();
    }
    if (!slot_ok) goto fail;
    _slot = (uint8_t)TRB_GET_SLOT(ev.d3);
    if (_slot == 0 || _slot > _max_slots) {
        put("xhci: bad slot id="); put_dec(_slot); put("\n");
        goto fail;
    }
    put("xhci: slot="); put_dec(_slot); put("\n");

    /* --- Device + input contexts (allocated once, reused on reconnect) --- */
    if (_dev_ctx == NULL) _dev_ctx = dma_page(bi, &_dev_ctx_pa);
    if (_in_ctx  == NULL) _in_ctx  = dma_page(bi, &_in_ctx_pa);
    if (_dev_ctx == NULL || _in_ctx == NULL) { put("xhci: ctx alloc failed\n"); goto fail; }

    /* DCBAA[slot] = device context */
    *(uint64_t *)(_dcbaa + _slot * 8) = (uint64_t)_dev_ctx_pa;

    /* EP0 ring */
    if (_ep0_mem == NULL) _ep0_mem = dma_page(bi, &_ep0_pa);
    if (_ep0_mem == NULL) { put("xhci: ep0 ring failed\n"); goto fail; }
    ring_init(&_ep0, _ep0_mem, _ep0_pa, 1);

    _ep0_mps = ep0_mps_for(_speed);

    /* Address Device */
    in_ctx_clear();
    slot_ctx_set(_in_ctx, in_slot_off(), _speed, port, 1);
    ep_ctx_set(_in_ctx, in_ep_off(1), 4 /*control*/, _ep0_mps, 0, (uint64_t)_ep0_pa);
    in_ctx_add(0);   /* slot */
    in_ctx_add(1);   /* EP0 */

    put("xhci: ictx="); put_hex(_in_ctx_pa);
    put(" dctx="); put_hex(_dev_ctx_pa);
    put(" ep0="); put_hex(_ep0_pa);
    put("\n");
    {
        uint32_t *c = (uint32_t *)_in_ctx;
        put("xhci: icc drop="); put_hex(c[0]);
        put(" add="); put_hex(c[1]);
        put(" slot0="); put_hex(c[in_slot_off() / 4]);
        put(" slot1="); put_hex(c[in_slot_off() / 4 + 1]);
        put(" ep0_1="); put_hex(c[in_ep_off(1) / 4 + 1]);
        put(" ep0_2="); put_hex(c[in_ep_off(1) / 4 + 2]);
        put("\n");
    }

    cc = cmd_run((uint32_t)(_in_ctx_pa & 0xffffffffu),
                 (uint32_t)(_in_ctx_pa >> 32),
                 0, TRB_MAKE(TRB_TYPE_ADDRESS_DEV) | ((uint32_t)_slot << 24), &ev);
    if (cc != 1) {
        put("xhci: address device failed cc="); put_dec((uint32_t)cc);
        put(" ev.d2="); put_hex(ev.d2);
        put(" ev.d3="); put_hex(ev.d3);
        put("\n");
        goto fail;
    }
    put("xhci: addressed\n");

    /* --- Buffers for control transfers --- */
    if (_data_buf == NULL) _data_buf = dma_page(bi, &_data_pa);
    if (_data_buf == NULL) { put("xhci: buf alloc failed\n"); goto fail; }

    /* --- Device descriptor: first 8 bytes ---
     * USB enumeration starts with the default EP0 MPS of 8 because
     * bMaxPacketSize0 is not known yet.  Reading all 18 bytes first makes
     * devices whose EP0 MPS is 16/32/64 overflow the 8-byte packet; the
     * transfer fails and the device is never addressed.  The Aula F75 is
     * a Full-speed device and may well use 64. */
    memset(_data_buf, 0, PAGE_SIZE);
    cc = get_descriptor(0x01, 0, 8);
    if (cc != 1) {
        put("xhci: get device desc8 failed cc="); put_dec((uint32_t)cc); put("\n");
        goto fail;
    }

    uint8_t mps0 = _data_buf[7];
    put("xhci: mps0="); put_dec(mps0); put("\n");
    if (mps0 != 0 && mps0 != _ep0_mps) {
        _ep0_mps = mps0;
        in_ctx_clear();
        slot_ctx_set(_in_ctx, in_slot_off(), _speed, port, 1);
        ep_ctx_set(_in_ctx, in_ep_off(1), 4, _ep0_mps, 0, (uint64_t)_ep0_pa);
        in_ctx_add(0);
        in_ctx_add(1);
        cc = cmd_run((uint32_t)(_in_ctx_pa & 0xffffffffu),
                     (uint32_t)(_in_ctx_pa >> 32),
                     0, TRB_MAKE(TRB_TYPE_EVAL_CTX) |
                        ((uint32_t)_slot << 24), &ev);
        put("xhci: ep0 mps -> "); put_dec(_ep0_mps);
        put(" eval cc="); put_dec((uint32_t)cc); put("\n");
        if (cc != 1) goto fail;
    }

    /* --- Full device descriptor --- */
    memset(_data_buf, 0, PAGE_SIZE);
    cc = get_descriptor(0x01, 0, 18);
    if (cc != 1) {
        put("xhci: get device desc failed cc="); put_dec((uint32_t)cc); put("\n");
        goto fail;
    }

    put("xhci: dev vid=");
    put_hex((uint64_t)(_data_buf[8] | (_data_buf[9] << 8)));
    put(" pid=");
    put_hex((uint64_t)(_data_buf[10] | (_data_buf[11] << 8)));
    put(" mps0=");
    put_dec(_data_buf[7]);
    put(" usb=");
    put_hex((uint64_t)(_data_buf[2] | (_data_buf[3] << 8)));
    put(" cls="); put_dec(_data_buf[4]);
    put("\n");

    /* --- Configuration descriptor --- */
    memset(_data_buf, 0, PAGE_SIZE);
    cc = get_descriptor(0x02, 0, 9);
    if (cc != 1) { put("xhci: get cfg hdr failed cc="); put_dec((uint32_t)cc); put("\n"); goto fail; }

    uint16_t total = (uint16_t)(_data_buf[2] | (_data_buf[3] << 8));
    if (total < 9 || total > 4096) { put("xhci: bad cfg length\n"); goto fail; }

    memset(_data_buf, 0, PAGE_SIZE);
    cc = get_descriptor(0x02, 0, total);
    if (cc != 1) { put("xhci: get cfg failed cc="); put_dec((uint32_t)cc); put("\n"); goto fail; }

    put("xhci: cfg total="); put_dec(total);
    put(" ifaces="); put_dec(_data_buf[4]); put("\n");
    dump_interfaces(_data_buf, total);

    uint8_t  kbd_ep_addr = 0;
    uint16_t kbd_mps = 0;
    uint8_t  kbd_ivl = 0;
    /* Prefer a true boot keyboard (protocol 1).  Only if none exists,
     * fall back to protocol 0 (many gaming keyboards default to it and
     * switch after SET_PROTOCOL).  This avoids picking a consumer-control
     * interface that also uses HID subclass 1. */
    int iface = find_boot_keyboard(_data_buf, total,
                                   &kbd_ep_addr, &kbd_mps, &kbd_ivl, 1);
    if (iface < 0) {
        iface = find_boot_keyboard(_data_buf, total,
                                   &kbd_ep_addr, &kbd_mps, &kbd_ivl, 0);
    }
    if (iface < 0) { put("xhci: no HID boot keyboard\n"); goto fail; }

    put("xhci: kbd iface="); put_dec((uint32_t)iface);
    put(" ep="); put_hex(kbd_ep_addr);
    put(" mps="); put_dec(kbd_mps);
    put(" ivl="); put_dec(kbd_ivl);
    put("\n");

    /* --- SET_CONFIGURATION --- */
    cc = ctrl_xfer(0x00, 0x09, 1, 0, 0);
    if (cc != 1) { put("xhci: set config failed cc="); put_dec((uint32_t)cc); put("\n"); goto fail; }

    /* --- HID SET_PROTOCOL(boot) --- */
    ctrl_xfer(0x21, 0x0B, 0, (uint16_t)iface, 0);

    /* --- Interrupt IN endpoint --- */
    _kbd_mps = kbd_mps;
    if (_kbd_mem == NULL) _kbd_mem = dma_page(bi, &_kbd_pa);
    if (_kbd_buf == NULL) _kbd_buf = dma_page(bi, &_kbd_buf_pa);
    if (_kbd_mem == NULL || _kbd_buf == NULL) { put("xhci: kbd ring failed\n"); goto fail; }
    memset(_kbd_buf, 0, 8);

    uint8_t dci = dci_of(kbd_ep_addr);
    ring_init(&_kbd_ep, _kbd_mem, _kbd_pa, dci);

    /* Interval encoding differs by speed. */
    uint8_t interval = kbd_ivl;
    if (_speed == SPEED_HIGH && kbd_ivl > 0 && kbd_ivl < 16) {
        interval = (uint8_t)(1u << (kbd_ivl - 1));
    }

    in_ctx_clear();
    slot_ctx_set(_in_ctx, in_slot_off(), _speed, port, dci);
    ep_ctx_set(_in_ctx, in_ep_off(dci), 7 /*interrupt IN*/, _kbd_mps, interval,
               (uint64_t)_kbd_pa);
    in_ctx_add(0);
    in_ctx_add(dci);

    cc = cmd_run((uint32_t)(_in_ctx_pa & 0xffffffffu), (uint32_t)(_in_ctx_pa >> 32),
                 0, TRB_MAKE(TRB_TYPE_CONFIG_EP) | ((uint32_t)_slot << 24), &ev);
    if (cc != 1) { put("xhci: configure ep failed cc="); put_dec((uint32_t)cc); put("\n"); goto fail; }

    put("xhci: keyboard armed (dci="); put_dec(dci); put(")\n");
    _kbd_port = port;
    _kbd_head = _kbd_tail = 0;
    memset(_prev_keys, 0, sizeof _prev_keys);
    _prev_mod = 0;
    _usb_up = true;
    drain_events();
    kbd_arm();
    _in_enum = false;
    return 0;

fail:
    _usb_up = false;
    _kbd_armed = false;
    _kbd_port = 0;
    /* Release the slot, otherwise a few failed ports exhaust all 64
     * slots and later Enable Slot commands fail with "no slots". */
    if (_slot != 0) {
        trb_t dev;
        int dcc = cmd_run(0, 0, 0,
                          TRB_MAKE(TRB_TYPE_DISABLE_SLOT) |
                          ((uint32_t)_slot << 24), &dev);
        put("xhci: disable slot "); put_dec(_slot);
        put(" cc="); put_dec((uint32_t)dcc); put("\n");
    }
    _slot = 0;
    _in_enum = false;
    return -1;
}

/* ------------------------------------------------------------------ */
/* Hotplug                                                             */
/* ------------------------------------------------------------------ */

/* Snapshot which root ports have something connected after the boot
 * scan.  Connected devices that were not a keyboard get a delayed retry
 * instead of being probed again immediately on the first console poll. */
static void snapshot_ports(void)
{
    for (uint8_t p = 1; p <= _max_ports; p++) {
        uint32_t st = rd32(_op_base + PORTSC(p));
        bool ccs = (st & PORTSC_CCS) != 0;
        _port_ccs[p] = ccs;
        if (ccs && !(_usb_up && p == _kbd_port)) {
            if (_port_fails[p] == 0) {
                _port_fails[p] = 1;
                _port_next_try[p] = us_deadline(1000000);
            }
        }
    }
}

static void hotplug_scan(void)
{
    for (int phase = 0; phase < 2; phase++) {
        for (uint8_t p = 1; p <= _max_ports; p++) {
            if (!_port_ccs[p]) continue;
            uint32_t st = rd32(_op_base + PORTSC(p));
            if ((st & PORTSC_CCS) == 0) continue;
            uint8_t spd = (uint8_t)PORTSC_SPEED(st);
            if ((spd < 4) != (phase == 0)) continue;
            if (_port_fails[p] >= HOTPLUG_MAX_FAILS) continue;
            if (rdtsc() < _port_next_try[p]) continue;

            put("xhci: hotplug probe port "); put_dec(p); put("\n");
            _port_fails[p]++;
            _usb_deadline = us_deadline(3000000);   /* 3 s per attempt */
            int r = enumerate_port(_bi, p);
            _usb_deadline = 0;
            if (r == 0) {
                _port_fails[p] = 0;
                _port_next_try[p] = 0;
                put("xhci: hotplug keyboard ready on port ");
                put_dec(p); put("\n");
                return;
            }
            _port_next_try[p] = us_deadline(1000000);
        }
    }
}

static void hotplug_poll(void)
{
    if (!_hc_ready || _in_enum) return;
    _hotplug_due = false;

    bool kbd_ok = false;
    for (uint8_t p = 1; p <= _max_ports; p++) {
        uint32_t st = rd32(_op_base + PORTSC(p));
        if (st & PORTSC_CHG) port_ack_changes(p, st);
        bool ccs = (st & PORTSC_CCS) != 0;
        if (ccs != _port_ccs[p]) {
            _port_ccs[p] = ccs;
            _port_fails[p] = 0;
            _port_next_try[p] = 0;
            if (!ccs && _usb_up && p == _kbd_port) disconnect_kbd();
        }
        if (_usb_up && p == _kbd_port &&
            (st & (PORTSC_CCS | PORTSC_PED)) == (PORTSC_CCS | PORTSC_PED))
            kbd_ok = true;
    }

    if (_usb_up) {
        /* A port reset or a device self-reset clears PED while CCS stays
         * set; re-enumerate instead of polling a dead endpoint forever. */
        if (!kbd_ok && _kbd_port != 0) disconnect_kbd();
        return;
    }
    hotplug_scan();
}

static int init_controller(seL4_BootInfo *bi, const pci_dev_t *dev,
                           seL4_CPtr irq_ctrl, seL4_CPtr notif,
                           seL4_CPtr irq_slot)
{
    put("xhci: found ");
    put_hex(dev->vendor); put(":"); put_hex(dev->device);
    put(" at "); put_dec(dev->bus); put(":"); put_dec(dev->dev); put("."); put_dec(dev->func);
    put(" bar0="); put_hex(dev->bar0_paddr);
    put(" size="); put_hex(dev->bar0_size);
    put("\n");

    if (dev->bar0_paddr == 0 || dev->bar0_size == 0) {
        put("xhci: BAR0 unusable\n");
        return -1;
    }

    if (!ferrix_iommu_init(bi, dev->bus, dev->dev, dev->func)) {
        put("xhci: IOMMU unavailable, DMA is physical\n");
    }

    /* pci_enable_device() in Linux also powers the function to D0.
     * Firmware may leave an unused xHCI in D3, in which case BAR0 reads
     * return 0xffffffff regardless of cache attributes. */
    uint8_t pmcap = pci_find_capability(dev->bus, dev->dev, dev->func, 0x01);
    if (pmcap != 0) {
        uint16_t pmcsr = pci_read16(dev->bus, dev->dev, dev->func,
                                    (uint8_t)(pmcap + 4));
        pci_write16(dev->bus, dev->dev, dev->func, (uint8_t)(pmcap + 4),
                    (uint16_t)((pmcsr & ~0x0003u) | 0x0000u));
        udelay(1000);
        put("xhci: PMCSR off="); put_hex(pmcap);
        put(" was="); put_hex(pmcsr);
        put(" now="); put_hex(pci_read16(dev->bus, dev->dev, dev->func,
                                         (uint8_t)(pmcap + 4)));
        put("\n");
    }

    /* Memory space + bus master on; clear Interrupt Disable so MSI/MSI-X
     * can actually be generated on real silicon. */
    uint16_t pcmd = pci_read16(dev->bus, dev->dev, dev->func, 0x04);
    uint16_t pcmd_new = (uint16_t)((pcmd & ~(1u << 10)) | 0x0006u);
    pci_write16(dev->bus, dev->dev, dev->func, 0x04, pcmd_new);

    seL4_Word mmio_len = dev->bar0_size;
    if (mmio_len > XHCI_MMIO_MAX) mmio_len = XHCI_MMIO_MAX;

    if (!ferrix_devmap(bi, (seL4_Word)dev->bar0_paddr, mmio_len, XHCI_VA, false, &_mmio_len)) {
        put("xhci: BAR map failed\n");
        return -1;
    }
    _mmio = (volatile uint8_t *)XHCI_VA;

    /* Real-hardware probe: if these are 0xffffffff the BAR is not mapped
     * where we think it is (or the controller does not respond). */
    put("xhci: mmio va="); put_hex(XHCI_VA);
    put(" bar0="); put_hex(dev->bar0_paddr);
    put(" cmd="); put_hex(pci_read16(dev->bus, dev->dev, dev->func, 0x04));
    put(" [0]="); put_hex(rd32(0x00));
    put(" [4]="); put_hex(rd32(0x04));
    put(" [10]="); put_hex(rd32(0x10));
    put(" [14]="); put_hex(rd32(0x14));
    put(" [18]="); put_hex(rd32(0x18));
    put("\n");

    uint8_t  caplen  = *(volatile uint8_t *)(_mmio + 0x00);
    uint32_t hcsp1   = rd32(0x04);
    uint32_t hccp1   = rd32(0x10);

    _max_slots  = hcsp1 & 0xff;
    _max_ports  = (hcsp1 >> 24) & 0xff;
    _ctx_stride = (hccp1 & (1u << 2)) ? 64 : 32;
    _op_base    = caplen;
    /* These were printed before being assigned in an earlier revision,
     * so every hardware log showed rt=0x0 db=0x0 and looked alarming. */
    _rt_base    = rd32(0x18) & ~0x1fu;
    _db_base    = rd32(0x14) & ~0x3u;

    put("xhci: caplen="); put_dec(caplen);
    put(" op="); put_hex(_op_base);
    put(" rt="); put_hex(_rt_base);
    put(" db="); put_hex(_db_base);
    put("\n");

    put("xhci: slots="); put_dec(_max_slots);
    put(" ports="); put_dec(_max_ports);
    put(" ctx="); put_dec(_ctx_stride);
    put(" hccp1="); put_hex(hccp1);
    put(" ac64="); put_dec(hccp1 & 1u);
    put("\n");

    if (_max_slots == 0 || _max_ports == 0) {
        put("xhci: implausible capabilities\n");
        return -1;
    }

    /* Reset.  Linux requires the HC to be halted, rejects all-ones
     * status, and waits 1 ms after asserting HCRST on Intel hosts. */
    uint32_t st0 = rd32(_op_base + USBSTS);
    if (st0 == 0xffffffffu) {
        put("xhci: controller not accessible\n");
        return -1;
    }
    if ((st0 & USBSTS_HCH) == 0) {
        uint32_t usbcmd = rd32(_op_base + USBCMD);
        wr32(_op_base + USBCMD, usbcmd & ~USBCMD_RS);
        if (wait_bits(_op_base + USBSTS, USBSTS_HCH, true, 100000) != 0) {
            put("xhci: will not halt\n");
            return -1;
        }
    }
    wr32(_op_base + USBCMD, USBCMD_HCRST);
    udelay(1000);                    /* XHCI_INTEL_HOST quirk */
    if (wait_bits(_op_base + USBCMD, USBCMD_HCRST, false, 1000000) != 0) {
        put("xhci: reset timed out\n");
        return -1;
    }
    if (wait_bits(_op_base + USBSTS, USBSTS_CNR, false, 1000000) != 0) {
        put("xhci: not ready\n");
        return -1;
    }

    if (controller_init(bi) != 0) { put("xhci: controller_init failed\n"); return -1; }

    trb_t ev;
    /* Bootstrap the event layout.  A No-Op always completes on slot 0
     * with CC = success, so if the first attempt reports failure the
     * completion code is being read from the wrong dword -- flip the
     * layout and retry once.  Whatever works here is what every later
     * command, transfer and interrupt uses. */
    int cc = cmd_run(0, 0, 0, TRB_MAKE(TRB_TYPE_NOOP), &ev);
    if (cc != 1) {
        _evt_cc_in_d2 = !_evt_cc_in_d2;
        drain_events();
        put("xhci: noop retry with ");
        put(_evt_cc_in_d2 ? "0.95 event layout\n" : "1.0 event layout\n");
        cc = cmd_run(0, 0, 0, TRB_MAKE(TRB_TYPE_NOOP), &ev);
    }
    if (cc != 1) { put("xhci: noop failed\n"); return -1; }
    put("xhci: event layout ");
    put(_evt_cc_in_d2 ? "0.95 (cc in d2, slot in d3)\n"
                      : "1.0 (cc and slot in d3)\n");

    /* Bind MSI/MSI-X as soon as the controller works, not after a keyboard
     * is found: with hotplug the keyboard may only be plugged in later,
     * and the port-change interrupt has to wake the console then. */
    if (msi_setup(dev, irq_ctrl, notif, irq_slot) != 0) {
        put("xhci: continuing with event polling only\n");
    }
    _hc_ready = true;

    /* Try every root port, several times.  On Intel silicon a USB2 device
     * often shows up first on the SuperSpeed companion port: that port
     * reports CCS and speed=4, but after reset the SS link goes to
     * PLS=Disabled and the real USB2 port becomes connected a moment
     * later.  A single pass would miss it.  USB2/unknown-speed ports are
     * probed before SuperSpeed ones in every round.  Rounds are 100 ms
     * apart instead of the old 500 ms, and each port is tried at most
     * twice. */
    uint8_t scan_tries[256];
    memset(scan_tries, 0, sizeof scan_tries);
    for (int round = 0; round < 3; round++) {
        if (rdtsc() >= _usb_deadline) {
            put("xhci: init deadline reached, starting without keyboard\n");
            goto scan_done;
        }

        /* If the controller died mid-scan every remaining port read
         * returns garbage and the log ends with the misleading "no HID
         * boot keyboard on any port".  Check the controller first, so the
         * verdict names the real cause. */
        uint32_t hcst = rd32(_op_base + USBSTS);
        if ((hcst & USBSTS_HCH) || (hcst & USBSTS_HSE)) {
            put("xhci: controller died during scan (usbsts=");
            put_hex(hcst);
            put(" hch="); put_dec((hcst & USBSTS_HCH) ? 1 : 0);
            put(" hse="); put_dec((hcst & USBSTS_HSE) ? 1 : 0);
            put("), abandoning USB\n");
            _hc_ready = false;
            return -1;
        }

        if (round != 0) udelay(100000);   /* give the companion port time */

        for (int phase = 0; phase < 2; phase++) {
            for (uint8_t p = 1; p <= _max_ports; p++) {
                if (rdtsc() >= _usb_deadline) {
                    put("xhci: init deadline reached, starting without keyboard\n");
                    goto scan_done;
                }
                uint32_t st = rd32(_op_base + PORTSC(p));
                uint8_t spd = (uint8_t)PORTSC_SPEED(st);
                bool usb2 = spd < 4;

                /* One full map on the first round, then only live ports. */
                if (round == 0 && phase == 0) {
                    put("xhci: scan port "); put_dec(p);
                    put(" portsc="); put_hex(st);
                    put(" speed="); put_dec(spd); put("\n");
                }
                if ((st & PORTSC_CCS) == 0) continue;
                if (usb2 != (phase == 0)) continue;
                if (scan_tries[p] >= 2) continue;
                scan_tries[p]++;

                put("xhci: probing port "); put_dec(p);
                put(" (round "); put_dec((uint32_t)round); put(")\n");
                if (enumerate_port(bi, p) == 0) {
                    _port_fails[p] = 0;
                    _port_next_try[p] = 0;
                    _port_ccs[p] = true;
                    snapshot_ports();
                    return 0;
                }
                put("xhci: port "); put_dec(p);
                put(" has no boot keyboard, trying next\n");
            }
        }
    }
    put("xhci: no HID boot keyboard on any port\n");
scan_done:
    snapshot_ports();
    return 0;   /* controller is ready; hotplug keeps watching */
}

int ferrix_usb_init(seL4_BootInfo *bi, seL4_CPtr irq_ctrl, seL4_CPtr notif,
                    seL4_CPtr irq_slot)
{
    xhci_read_tsc(bi);
    _bi = bi;
    /* Build tag: lets the user verify a flashed ISO is the latest one. */
    put("xhci: built " __DATE__ " " __TIME__ "\n");
    _usb_deadline = us_deadline(5000000);   /* never block userspace >5 s */
    if (!pci_init(bi)) { put("xhci: pci_init failed\n"); return -1; }

    pci_dev_t dev;
    for (int i = 0; pci_find_xhci_nth(i, &dev); i++) {
        put("xhci: trying controller "); put_dec((uint32_t)i + 1); put("\n");
        if (init_controller(bi, &dev, irq_ctrl, notif, irq_slot) == 0) {
            if (_usb_up)
                put("xhci: ===== USB init OK, keyboard armed =====\n");
            else
                put("xhci: ===== USB init OK, waiting for keyboard (hotplug) =====\n");
            _usb_deadline = 0;   /* runtime waits use local timeouts */
            _next_hotplug = us_deadline(HOTPLUG_POLL_US);
            return 0;
        }
        put("xhci: controller failed, trying next\n");
        _usb_up = false;
        _kbd_armed = false;
        _hc_ready = false;
    }
    _usb_deadline = 0;
    /* One unmistakable line for photo/serial reports: the reader should not
     * have to scan the whole enumeration trace to learn the verdict. */
    put("xhci: ===== USB init FAILED, booting without keyboard =====\n");
    return -1;
}

seL4_CPtr ferrix_usb_irq_slot(void) { return _usb_irq_slot; }
