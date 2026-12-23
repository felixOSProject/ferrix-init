/*
 * xhci — USB host controller driver with HID boot keyboard support.
 *
 * The controller layer is a port of OpenBSD sys/dev/usb/xhci.c
 * (rev 1.20, 2026-12-22) and xhcireg.h onto the seL4 root task:
 *   - same register offsets and 32-bit LO/HI accessors (XOWRITE4/XRWRITE4)
 *   - same reset/init/config sequence (xhci_reset, xhci_init, xhci_config)
 *   - same single-segment ring model and cycle-bit/link handling
 *   - same command submission and event decoding
 *   - same endpoint context calculation (interval, maxburst, txinfo)
 *   - Address Device with BSR=1 before the device descriptor is read,
 *     then BSR=0 (required for Low/Full speed devices)
 *
 * What is adapted: bus_dma -> dma_page() (4 KiB pages, IOMMU-mapped),
 * usbd/usb_transfer -> synchronous control transfers on EP0, and the
 * OpenBSD hubd enumeration -> our small descriptor walker + HID boot
 * keyboard setup.  Runtime hotplug is kept from the previous revision.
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

static void mfence(void) { __sync_synchronize(); }

/* seL4 publishes the calibrated TSC frequency in MHz in extra bootinfo. */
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

/* One zeroed 4 KiB page of DMA memory (CPU + IOMMU mapped). */
static void *dma_page(seL4_BootInfo *bi, seL4_Word *out_pa)
{
    if (_dma_pages_used >= DMA_MAX_PAGES) return NULL;

    seL4_CPtr frame = ferrix_retype(bi, seL4_X86_4K, 12);
    if (frame == seL4_CapNull) return NULL;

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
        return NULL;
    }

    memset((void *)va, 0, PAGE_SIZE);
    _dma_frames[_dma_pages_used] = dma_frame;
    _dma_pages_used++;
    return (void *)va;
}

/* ------------------------------------------------------------------ */
/* OpenBSD xhcireg.h register/TRB definitions                          */
/* ------------------------------------------------------------------ */

/* Capability registers */
#define XHCI_CAPLENGTH      0x00
#define XHCI_HCIVERSION     0x02
#define XHCI_HCSPARAMS1     0x04
#define XHCI_HCSPARAMS2     0x08
#define XHCI_HCCPARAMS      0x10
#define XHCI_DBOFF          0x14
#define XHCI_RTSOFF         0x18

#define XHCI_HCS1_DEVSLOT_MAX(x) ((x) & 0xff)
#define XHCI_HCS1_N_PORTS(x)     (((x) >> 24) & 0xff)
#define XHCI_HCS2_SPB_MAX(x)     ((((x) >> 16) & 0x3e0) | (((x) >> 27) & 0x1f))
#define XHCI_HCC_CSZ(x)          (((x) >> 2) & 0x1)

/* Operational registers (offset from sc_oper_off) */
#define XHCI_USBCMD         0x00
#define XHCI_CMD_RS         (1u << 0)
#define XHCI_CMD_HCRST      (1u << 1)
#define XHCI_CMD_INTE       (1u << 2)

#define XHCI_USBSTS         0x04
#define XHCI_STS_HCH        (1u << 0)
#define XHCI_STS_HSE        (1u << 2)
#define XHCI_STS_PCD        (1u << 4)
#define XHCI_STS_CNR        (1u << 11)
#define XHCI_STS_HCE        (1u << 12)

#define XHCI_CRCR_LO        0x18
#define XHCI_CRCR_LO_RCS    0x00000001u
#define XHCI_CRCR_LO_CS     0x00000002u
#define XHCI_CRCR_LO_CA     0x00000004u
#define XHCI_CRCR_LO_CRR    0x00000008u
#define XHCI_CRCR_HI        0x1c
#define XHCI_DCBAAP_LO      0x30
#define XHCI_DCBAAP_HI      0x34
#define XHCI_CONFIG         0x38
#define XHCI_CONFIG_SLOTS_MASK 0x000000ffu

#define XHCI_PORTSC(n)      (0x3f0 + (0x10 * (n)))
#define XHCI_PS_CCS         0x00000001u
#define XHCI_PS_PED         0x00000002u
#define XHCI_PS_OCA         0x00000008u
#define XHCI_PS_PR          0x00000010u
#define XHCI_PS_GET_PLS(x)  (((x) >> 5) & 0xf)
#define XHCI_PS_PP          0x00000200u
#define XHCI_PS_SPEED(x)    (((x) >> 10) & 0xf)
#define XHCI_PS_LWS         0x00010000u
#define XHCI_PS_CSC         0x00020000u
#define XHCI_PS_PEC         0x00040000u
#define XHCI_PS_WRC         0x00080000u
#define XHCI_PS_OCC         0x00100000u
#define XHCI_PS_PRC         0x00200000u
#define XHCI_PS_PLC         0x00400000u
#define XHCI_PS_CEC         0x00800000u
#define XHCI_PS_CLEAR       0x80ff01ffu
#define XHCI_PS_CHANGE      (XHCI_PS_CSC | XHCI_PS_PEC | XHCI_PS_WRC | \
                             XHCI_PS_OCC | XHCI_PS_PRC | XHCI_PS_PLC | \
                             XHCI_PS_CEC)

/* Runtime registers (offset from sc_runt_off) */
#define XHCI_IMAN(n)        (0x0020 + (0x20 * (n)))
#define XHCI_IMAN_INTR_ENA  0x00000002u
#define XHCI_IMOD(n)        (0x0024 + (0x20 * (n)))
#define XHCI_IMOD_DEFAULT   0x000001F4u
#define XHCI_ERSTSZ(n)      (0x0028 + (0x20 * (n)))
#define XHCI_ERSTBA_LO(n)   (0x0030 + (0x20 * (n)))
#define XHCI_ERSTBA_HI(n)   (0x0034 + (0x20 * (n)))
#define XHCI_ERDP_LO(n)     (0x0038 + (0x20 * (n)))
#define XHCI_ERDP_LO_BUSY   0x00000008u
#define XHCI_ERDP_HI(n)     (0x003c + (0x20 * (n)))

/* Port speeds: xHCI PORTSC encoding, same constants as OpenBSD. */
#define XHCI_SPEED_FULL     1
#define XHCI_SPEED_LOW      2
#define XHCI_SPEED_HIGH     3
#define XHCI_SPEED_SUPER    4

/* TRB layout: d0/d1 = paddr (64-bit), d2 = status, d3 = flags. */
typedef struct { uint32_t d0, d1, d2, d3; } trb_t;

#define XHCI_TRB_CYCLE      (1u << 0)
#define XHCI_TRB_LINKSEG    (1u << 1)   /* TC: toggle cycle on link */
#define XHCI_TRB_ISP        (1u << 2)
#define XHCI_TRB_CHAIN      (1u << 4)
#define XHCI_TRB_IOC        (1u << 5)
#define XHCI_TRB_IDT        (1u << 6)
#define XHCI_TRB_BSR        (1u << 9)
#define XHCI_TRB_DIR_IN     (1u << 16)
#define XHCI_TRB_TRT_OUT    (2u << 16)
#define XHCI_TRB_TRT_IN     (3u << 16)
#define XHCI_TRB_GET_EP(x)  (((x) >> 16) & 0x1f)
#define XHCI_TRB_SET_EP(x)  (((x) & 0x1f) << 16)
#define XHCI_TRB_GET_SLOT(x) (((x) >> 24) & 0xff)
#define XHCI_TRB_SET_SLOT(x) (((x) & 0xff) << 24)
#define XHCI_TRB_PORTID(x)  (((x) >> 24) & 0xff)
#define XHCI_TRB_TYPE_MASK  0xfc00u
#define XHCI_TRB_TYPE(x)    (((x) & XHCI_TRB_TYPE_MASK) >> 10)
#define XHCI_TRB_GET_CODE(x) (((x) >> 24) & 0xff)

#define XHCI_TRB_TYPE_NORMAL        (1u << 10)
#define XHCI_TRB_TYPE_SETUP         (2u << 10)
#define XHCI_TRB_TYPE_DATA          (3u << 10)
#define XHCI_TRB_TYPE_STATUS        (4u << 10)
#define XHCI_TRB_TYPE_LINK          (6u << 10)

#define XHCI_CMD_ENABLE_SLOT        (9u << 10)
#define XHCI_CMD_DISABLE_SLOT       (10u << 10)
#define XHCI_CMD_ADDRESS_DEVICE     (11u << 10)
#define XHCI_CMD_CONFIG_EP          (12u << 10)
#define XHCI_CMD_EVAL_CTX           (13u << 10)
#define XHCI_CMD_NOOP               (23u << 10)

#define XHCI_EVT_XFER               (32u << 10)
#define XHCI_EVT_CMD_COMPLETE       (33u << 10)
#define XHCI_EVT_PORT_CHANGE        (34u << 10)

#define XHCI_CODE_SUCCESS           1
#define XHCI_CODE_BABBLE            3
#define XHCI_CODE_TXERR             4
#define XHCI_CODE_STALL             6
#define XHCI_CODE_SHORT_XFER        13
#define XHCI_CODE_SPLITERR          36

/* OpenBSD xhcivar.h */
#define XHCI_CMD_TIMEOUT_US         500000u
#define XHCI_ADDR_TIMEOUT_US        1000000u
#define XHCI_MAX_CMDS               16u
/* OpenBSD uses 1024 event TRBs (16 KiB contiguous DMA).  One dma_page()
 * is 4 KiB, so the event ring is one page = 256 TRBs. */
#define XHCI_MAX_EVTS               256u
#define XHCI_MAX_XFER               256u

static uint32_t _op_base, _rt_base, _db_base;
static uint32_t _max_slots, _max_ports, _ctx_stride;
static uint32_t _hccparams;

/* 32-bit register accessors matching OpenBSD XOWRITE4/XRWRITE4/XDWRITE4.
 * All 64-bit registers are written LO then HI, exactly as OpenBSD does. */
static inline uint32_t ore(uint32_t off)
{
    return *(volatile uint32_t *)(_mmio + _op_base + off);
}
static inline void owr(uint32_t off, uint32_t v)
{
    *(volatile uint32_t *)(_mmio + _op_base + off) = v;
}
static inline uint32_t rre(uint32_t off)
{
    return *(volatile uint32_t *)(_mmio + _rt_base + off);
}
static inline void rwr(uint32_t off, uint32_t v)
{
    *(volatile uint32_t *)(_mmio + _rt_base + off) = v;
}
static inline void doorbell(uint32_t slot, uint32_t target)
{
    mfence();
    *(volatile uint32_t *)(_mmio + _db_base + 4u * slot) = target;
}

/* ------------------------------------------------------------------ */
/* Rings (OpenBSD struct xhci_ring)                                    */
/* ------------------------------------------------------------------ */

typedef struct {
    trb_t    *trbs;
    seL4_Word pa;
    uint32_t  ntrb;
    uint32_t  index;
    uint32_t  toggle;   /* producer/consumer cycle state: 0 or 1 */
    uint8_t   dci;
} xring_t;

static xring_t _cmd_ring;
static xring_t _evt_ring;
static xring_t _ep0;
static xring_t _kbd_ep;

static seL4_Word _dcbaa_pa;
static uint8_t  *_dcbaa;
static seL4_Word _erst_pa;

static void ring_reset(xring_t *r, bool with_link)
{
    memset(r->trbs, 0, (size_t)r->ntrb * sizeof(trb_t));
    r->index = 0;
    r->toggle = XHCI_TRB_CYCLE;

    /* One segment per ring: link the tail TRB back to the head. */
    if (with_link) {
        trb_t *lnk = &r->trbs[r->ntrb - 1];
        lnk->d0 = (uint32_t)(r->pa & 0xffffffffu);
        lnk->d1 = (uint32_t)(r->pa >> 32);
        lnk->d2 = 0;
        lnk->d3 = XHCI_TRB_TYPE_LINK | XHCI_TRB_LINKSEG | XHCI_TRB_CYCLE;
    }
}

/* OpenBSD xhci_ring_produce: returns next free TRB and the cycle bit to
 * use for it (captured before the wrap may flip r->toggle). */
static trb_t *ring_produce(xring_t *r, uint32_t *toggle_out)
{
    *toggle_out = r->toggle;

    if (r->index == 0) {
        trb_t *lnk = &r->trbs[r->ntrb - 1];
        trb_t *prev = &r->trbs[r->ntrb - 2];

        lnk->d3 &= ~XHCI_TRB_CHAIN;
        if (prev->d3 & XHCI_TRB_CHAIN)
            lnk->d3 |= XHCI_TRB_CHAIN;
        lnk->d3 ^= XHCI_TRB_CYCLE;
    }

    trb_t *trb = &r->trbs[r->index++];
    if (r->index == (r->ntrb - 1)) {
        r->index = 0;
        r->toggle ^= 1u;
    }
    return trb;
}

/* OpenBSD xhci_ring_consume */
static trb_t *ring_consume(xring_t *r)
{
    trb_t *trb = &r->trbs[r->index];
    if (r->toggle != (trb->d3 & XHCI_TRB_CYCLE))
        return NULL;
    r->index++;
    if (r->index == r->ntrb) {
        r->index = 0;
        r->toggle ^= 1u;
    }
    return trb;
}

static bool ring_alloc_page(seL4_BootInfo *bi, xring_t *r, uint32_t ntrb,
                            bool with_link, uint8_t dci)
{
    if (r->trbs == NULL) {
        seL4_Word pa;
        void *mem = dma_page(bi, &pa);
        if (mem == NULL) return false;
        r->trbs = (trb_t *)mem;
        r->pa = pa;
        r->ntrb = ntrb;
    }
    r->dci = dci;
    ring_reset(r, with_link);
    return true;
}

/* ------------------------------------------------------------------ */
/* Events, ports, hotplug state                                        */
/* ------------------------------------------------------------------ */

static void disconnect_kbd(void);          /* forward */
static void kbd_event(const trb_t *ev);    /* forward */
static void hotplug_poll(void);            /* forward */

static bool event_poll(trb_t *out)
{
    trb_t *trb = ring_consume(&_evt_ring);
    if (trb == NULL) return false;
    *out = *trb;

    /* OpenBSD xhci_event_dequeue: ERDP = current dequeue pointer | BUSY */
    uint64_t p = (uint64_t)_evt_ring.pa + (uint64_t)_evt_ring.index * sizeof(trb_t);
    rwr(XHCI_ERDP_LO(0), (uint32_t)p | XHCI_ERDP_LO_BUSY);
    rwr(XHCI_ERDP_HI(0), (uint32_t)(p >> 32));
    return true;
}

/* Clear all latched change bits: OpenBSD root hub CLEAR_PORT_FEATURE
 * does v = read & ~PS_CLEAR; write(v | bit). */
static void port_ack_changes(uint8_t port, uint32_t st)
{
    uint32_t v = st & ~XHCI_PS_CLEAR;
    owr(XHCI_PORTSC(port), v | (st & XHCI_PS_CHANGE));
}

static void port_note_state(uint8_t port, uint32_t st)
{
    if (port == 0 || port > _max_ports) return;
    bool ccs = (st & XHCI_PS_CCS) != 0;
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

/* OpenBSD xhci_event_port_change: port id is TRB paddr bits 31:24. */
static void handle_port_change_evt(const trb_t *ev)
{
    uint8_t port = (uint8_t)XHCI_TRB_PORTID(ev->d0);
    if (port == 0 || port > _max_ports) return;
    uint32_t st = ore(XHCI_PORTSC(port));
    if (st & XHCI_PS_CHANGE) port_ack_changes(port, st);
    if (!_in_enum) port_note_state(port, st);
}

/* ------------------------------------------------------------------ */
/* Command ring (OpenBSD xhci_command_submit + xhci_cmd_*)             */
/* ------------------------------------------------------------------ */

static uint64_t _usb_deadline;

static uint64_t us_deadline(uint32_t us)
{
    uint64_t hz = _tsc_hz ? _tsc_hz : 3000000000ULL;
    return rdtsc() + ((uint64_t)us * hz) / 1000000ULL;
}

static uint64_t usb_deadline(uint32_t us)
{
    uint64_t d = us_deadline(us);
    return (_usb_deadline != 0 && d > _usb_deadline) ? _usb_deadline : d;
}

static void dump_controller_state(const char *why)
{
    uint32_t cmd = ore(XHCI_USBCMD);
    uint32_t st  = ore(XHCI_USBSTS);
    put("xhci: "); put(why);
    put(" usbcmd="); put_hex(cmd);
    put(" usbsts="); put_hex(st);
    put(" hch="); put_dec((st & XHCI_STS_HCH) ? 1 : 0);
    put(" hse="); put_dec((st & XHCI_STS_HSE) ? 1 : 0);
    put(" cnr="); put_dec((st & XHCI_STS_CNR) ? 1 : 0);
    put(" crcr="); put_hex(ore(XHCI_CRCR_LO));
    put(":"); put_hex(ore(XHCI_CRCR_HI));
    put(" erstsz="); put_hex(rre(XHCI_ERSTSZ(0)));
    put(" erdp="); put_hex(rre(XHCI_ERDP_LO(0)));
    put(":"); put_hex(rre(XHCI_ERDP_HI(0)));
    put(" evtidx="); put_dec(_evt_ring.index);
    put("\n");
}

/* Returns 0 when the command completed with CC_SUCCESS, -1 otherwise.
 * On success *out_evt holds the Command Completion Event. */
static int cmd_run(uint32_t d0, uint32_t d1, uint32_t d2, uint32_t d3,
                   uint32_t timeout_us, trb_t *out_evt)
{
    uint32_t idx = _cmd_ring.index;
    uint32_t toggle;
    trb_t *trb = ring_produce(&_cmd_ring, &toggle);

    trb->d0 = d0;
    trb->d1 = d1;
    trb->d2 = d2;
    trb->d3 = d3 | toggle;

    uint64_t trb_pa = (uint64_t)_cmd_ring.pa + (uint64_t)idx * sizeof(trb_t);
    mfence();
    doorbell(0, 0);

    uint64_t deadline = usb_deadline(timeout_us);
    while (rdtsc() < deadline) {
        trb_t ev;
        if (!event_poll(&ev)) { __asm__ volatile("pause"); continue; }
        uint8_t type = (uint8_t)XHCI_TRB_TYPE(ev.d3);
        if (type == XHCI_TRB_TYPE(XHCI_EVT_PORT_CHANGE)) {
            handle_port_change_evt(&ev);
            continue;
        }
        if (type == XHCI_TRB_TYPE(XHCI_EVT_XFER)) {
            kbd_event(&ev);
            continue;
        }
        if (type != XHCI_TRB_TYPE(XHCI_EVT_CMD_COMPLETE)) continue;

        uint64_t ev_cmd = ((uint64_t)ev.d1 << 32) | (ev.d0 & ~0xFULL);
        if (ev_cmd != (trb_pa & ~0xFULL)) continue;
        if (out_evt != NULL) *out_evt = ev;
        return (XHCI_TRB_GET_CODE(ev.d2) == XHCI_CODE_SUCCESS) ? 0 : -1;
    }

    put("xhci: cmd timeout type=");
    put_dec(XHCI_TRB_TYPE(d3));
    put("\n");
    dump_controller_state("cmd timeout state");
    return -1;
}

static int cmd_enable_slot(uint8_t *slot)
{
    trb_t ev;
    if (cmd_run(0, 0, 0, XHCI_CMD_ENABLE_SLOT, XHCI_CMD_TIMEOUT_US, &ev) != 0)
        return -1;
    *slot = (uint8_t)XHCI_TRB_GET_SLOT(ev.d3);
    return 0;
}

static int cmd_disable_slot(uint8_t slot)
{
    return cmd_run(0, 0, 0,
                   XHCI_CMD_DISABLE_SLOT | XHCI_TRB_SET_SLOT(slot),
                   XHCI_CMD_TIMEOUT_US, NULL);
}

static int cmd_address_device(uint8_t slot, seL4_Word ictx_pa, bool bsr)
{
    uint32_t flags = XHCI_CMD_ADDRESS_DEVICE | XHCI_TRB_SET_SLOT(slot);
    if (bsr) flags |= XHCI_TRB_BSR;
    return cmd_run((uint32_t)ictx_pa, (uint32_t)(ictx_pa >> 32), 0, flags,
                   XHCI_ADDR_TIMEOUT_US, NULL);
}

static int cmd_config_ep(uint8_t slot, seL4_Word ictx_pa)
{
    return cmd_run((uint32_t)ictx_pa, (uint32_t)(ictx_pa >> 32), 0,
                   XHCI_CMD_CONFIG_EP | XHCI_TRB_SET_SLOT(slot),
                   XHCI_CMD_TIMEOUT_US, NULL);
}

static int cmd_noop(void)
{
    return cmd_run(0, 0, 0, XHCI_CMD_NOOP, XHCI_CMD_TIMEOUT_US, NULL);
}

/* ------------------------------------------------------------------ */
/* Contexts (OpenBSD xhci_context_setup)                               */
/* ------------------------------------------------------------------ */

static uint8_t *_dev_ctx;       static seL4_Word _dev_ctx_pa;
static uint8_t *_in_ctx;        static seL4_Word _in_ctx_pa;
static uint8_t *_data_buf;      static seL4_Word _data_pa;
static uint8_t *_kbd_buf;       static seL4_Word _kbd_buf_pa;
static uint8_t  _slot;
static uint8_t  _speed;
static uint16_t _ep0_mps;
static uint16_t _kbd_mps;

static void in_ctx_clear(void) { memset(_in_ctx, 0, PAGE_SIZE); }

static void in_ctx_add(uint8_t dci)
{
    uint32_t *icc = (uint32_t *)_in_ctx;
    icc[1] |= 1u << dci;
}

static uint32_t in_slot_off(void) { return _ctx_stride; }
static uint32_t in_ep_off(uint8_t dci) { return _ctx_stride * ((uint32_t)dci + 1); }

static void slot_ctx_set(uint8_t *base, uint32_t off, uint8_t speed,
                         uint8_t rhport, uint8_t dci)
{
    uint32_t *c = (uint32_t *)(base + off);
    c[0] = ((uint32_t)(dci & 0x1f) << 27) | ((uint32_t)(speed & 0xf) << 20);
    c[1] = (uint32_t)rhport << 16;
    c[2] = 0;
    c[3] = 0;
}

/* OpenBSD ep context: info_lo = interval, info_hi = CERR/EPTYPE/MAXB/MPS,
 * deqp = ring dequeue pointer | toggle (DCS), txinfo = ESIT|ATL. */
static void ep_ctx_set(uint8_t *base, uint32_t off, uint8_t eptype,
                       uint16_t mps, uint8_t maxb, uint8_t cerr,
                       uint8_t interval, uint32_t txinfo, uint64_t deqp)
{
    uint32_t *c = (uint32_t *)(base + off);
    c[0] = (uint32_t)interval << 16;
    c[1] = ((uint32_t)(cerr & 3) << 1) |
           ((uint32_t)(eptype & 7) << 3) |
           ((uint32_t)maxb << 8) |
           ((uint32_t)(mps & 0x7ff) << 16);
    c[2] = (uint32_t)(deqp & 0xfffffff0u) | (uint32_t)(deqp & 1u);
    c[3] = (uint32_t)(deqp >> 32);
    c[4] = txinfo;
}

static uint8_t dci_of(uint8_t ep_addr)
{
    uint8_t num = ep_addr & 0x0f;
    return (uint8_t)(num * 2 + ((ep_addr & 0x80) ? 1 : 0));
}

static uint32_t fls32(uint32_t v)
{
    uint32_t r = 0;
    while (v != 0) { r++; v >>= 1; }
    return r;
}

static uint32_t xhci_linear_interval(uint8_t bInterval)
{
    uint32_t ival = bInterval;
    if (ival < 1) ival = 1;
    if (ival > 255) ival = 255;
    return fls32(ival) - 1;
}

static uint32_t xhci_exponential_interval(uint8_t bInterval)
{
    uint32_t ival = bInterval;
    if (ival < 1) ival = 1;
    if (ival > 16) ival = 16;
    return ival - 1;
}

/* OpenBSD xhci_pipe_interval. xfertype: 0 control, 1 iso, 2 bulk, 3 int. */
static uint8_t xhci_pipe_interval(uint8_t speed, uint8_t xfertype, uint8_t bInterval)
{
    uint32_t ival;
    if (xfertype == 0 || xfertype == 2) {
        ival = 0;
    } else {
        switch (speed) {
        case XHCI_SPEED_FULL:
            if (xfertype == 1)
                ival = xhci_exponential_interval(bInterval) + 3;
            else
                ival = xhci_linear_interval(bInterval) + 3;
            break;
        case XHCI_SPEED_LOW:
            ival = xhci_linear_interval(bInterval) + 3;
            break;
        default:   /* high / super */
            ival = xhci_exponential_interval(bInterval);
            break;
        }
    }
    if (ival > 15) ival = 15;
    return (uint8_t)ival;
}

/* OpenBSD xhci_pipe_maxburst */
static uint8_t xhci_pipe_maxburst(uint8_t speed, uint8_t xfertype, uint16_t mps)
{
    if (speed == XHCI_SPEED_HIGH && (xfertype == 1 || xfertype == 3))
        return (uint8_t)((mps >> 11) & 0x3);
    return 0;
}

/* OpenBSD xhci_get_txinfo */
static uint32_t xhci_get_txinfo(uint8_t xfertype, uint16_t mps)
{
    uint32_t mep = 0, atl = 0;
    switch (xfertype) {
    case 0:  /* control */
        mep = 0;
        atl = 8;
        break;
    case 1:  /* iso */
    case 3:  /* interrupt */
        mep = (uint32_t)(((mps >> 11) & 3) + 1) * (uint32_t)(mps & 0x7ff);
        atl = mep;
        break;
    default:
        mep = 0;
        atl = 0;
        break;
    }
    return (mep << 16) | (atl & 0xffff);
}

static uint16_t ep0_mps_for(uint8_t speed)
{
    switch (speed) {
    case XHCI_SPEED_FULL:
    case XHCI_SPEED_LOW:
        return 8;
    case XHCI_SPEED_HIGH:
        return 64;
    default:
        return 512;
    }
}

/* ------------------------------------------------------------------ */
/* Control transfers (OpenBSD xhci_device_ctrl_start)                  */
/* ------------------------------------------------------------------ */

static int ctrl_xfer(uint8_t bmRequestType, uint8_t bRequest,
                     uint16_t wValue, uint16_t wIndex, uint16_t wLength)
{
    bool dir_in = (bmRequestType & 0x80) != 0;

    uint32_t setup_lo = (uint32_t)bmRequestType
                      | ((uint32_t)bRequest << 8)
                      | ((uint32_t)(wValue & 0xff) << 16)
                      | ((uint32_t)(wValue >> 8) << 24);
    uint32_t setup_hi = (uint32_t)(wIndex & 0xff)
                      | ((uint32_t)(wIndex >> 8) << 8)
                      | ((uint32_t)(wLength & 0xff) << 16)
                      | ((uint32_t)(wLength >> 8) << 24);

    /* Setup Stage: IDT=1, TRT encodes the direction of the data stage.
     * Like OpenBSD, write the Setup TRB with the inverted cycle bit and
     * flip it only after Data and Status TRBs are in place, so the HC
     * can never start a partially built TD. */
    uint32_t toggle;
    trb_t *t_setup = ring_produce(&_ep0, &toggle);
    uint32_t setup_toggle = toggle;
    uint32_t sf = XHCI_TRB_TYPE_SETUP | XHCI_TRB_IDT | (setup_toggle ^ 1u);
    if (wLength != 0)
        sf |= dir_in ? XHCI_TRB_TRT_IN : XHCI_TRB_TRT_OUT;
    t_setup->d0 = setup_lo;
    t_setup->d1 = setup_hi;
    t_setup->d2 = 8;
    t_setup->d3 = sf;
    uint64_t setup_pa = (uint64_t)_ep0.pa +
                        (uint64_t)(t_setup - _ep0.trbs) * sizeof(trb_t);

    /* Data Stage: ISP on reads, DIR_IN on reads. */
    uint64_t data_pa = 0;
    if (wLength != 0) {
        trb_t *t_data = ring_produce(&_ep0, &toggle);
        t_data->d0 = (uint32_t)(_data_pa & 0xffffffffu);
        t_data->d1 = (uint32_t)(_data_pa >> 32);
        t_data->d2 = wLength;   /* TD size = 0 for a single TRB */
        uint32_t df = XHCI_TRB_TYPE_DATA | toggle;
        if (dir_in) df |= XHCI_TRB_DIR_IN | XHCI_TRB_ISP;
        t_data->d3 = df;
        data_pa = (uint64_t)_ep0.pa +
                  (uint64_t)(t_data - _ep0.trbs) * sizeof(trb_t);
    }

    /* Status Stage: IOC here; DIR_IN when there is no data-IN stage. */
    trb_t *t_status = ring_produce(&_ep0, &toggle);
    t_status->d0 = 0;
    t_status->d1 = 0;
    t_status->d2 = 0;
    uint32_t stf = XHCI_TRB_TYPE_STATUS | XHCI_TRB_IOC | toggle;
    if (wLength == 0 || !dir_in) stf |= XHCI_TRB_DIR_IN;
    t_status->d3 = stf;
    uint64_t status_pa = (uint64_t)_ep0.pa +
                         (uint64_t)(t_status - _ep0.trbs) * sizeof(trb_t);

    mfence();
    t_setup->d3 ^= XHCI_TRB_CYCLE;   /* now the whole TD is visible */
    mfence();
    doorbell(_slot, 1);

    uint64_t deadline = usb_deadline(1000000);
    while (rdtsc() < deadline) {
        trb_t ev;
        if (!event_poll(&ev)) { __asm__ volatile("pause"); continue; }
        uint8_t type = (uint8_t)XHCI_TRB_TYPE(ev.d3);
        if (type == XHCI_TRB_TYPE(XHCI_EVT_PORT_CHANGE)) {
            handle_port_change_evt(&ev);
            continue;
        }
        if (type != XHCI_TRB_TYPE(XHCI_EVT_XFER)) continue;
        if (XHCI_TRB_GET_SLOT(ev.d3) != _slot) continue;
        if (XHCI_TRB_GET_EP(ev.d3) != 1) continue;

        uint64_t ev_trb = ((uint64_t)ev.d1 << 32) | (ev.d0 & ~0xFULL);
        uint8_t cc = (uint8_t)XHCI_TRB_GET_CODE(ev.d2);

        /* Complete only on the Status TRB (the last TRB of the TD with
         * IOC).  A Short Packet on the Data TRB (ISP) is just an early
         * notification; any other event for our endpoint is either a
         * Data/Setup completion or a stale event from an older transfer,
         * and must not be mistaken for this transfer's completion. */
        if (ev_trb == status_pa) {
            if (cc == XHCI_CODE_SUCCESS || cc == XHCI_CODE_SHORT_XFER)
                return 0;
            put("xhci: ctrl xfer failed cc="); put_dec(cc); put("\n");
            return -1;
        }
        if (data_pa != 0 && ev_trb == data_pa) {
            if (cc == XHCI_CODE_SUCCESS || cc == XHCI_CODE_SHORT_XFER)
                continue;
            put("xhci: ctrl data failed cc="); put_dec(cc); put("\n");
            return -1;
        }
        if (ev_trb == setup_pa) {
            if (cc == XHCI_CODE_SUCCESS || cc == XHCI_CODE_SHORT_XFER)
                continue;
            put("xhci: ctrl setup failed cc="); put_dec(cc); put("\n");
            return -1;
        }
        /* Stale event for an older TRB: drop it and keep waiting. */
    }
    put("xhci: ctrl xfer timeout\n");
    return -1;
}

static int get_descriptor(uint8_t type, uint8_t index, uint16_t len)
{
    for (int i = 0; i < 3; i++) {
        if (ctrl_xfer(0x80, 0x06, (uint16_t)((type << 8) | index), 0, len) == 0)
            return 0;
        udelay(5000);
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
    if (next == _kbd_tail) return;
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
    'a','b','c','d','e','f','g','h','i','j','k','l','m',
    'n','o','p','q','r','s','t','u','v','w','x','y','z',
    '1','2','3','4','5','6','7','8','9','0',
    '\n', 0x1b, '\b', '\t', ' ',
    '-','=','[',']','\\','\\',';','\'','`',',','.','/'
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
/* Interrupt IN endpoint and hotplug pump                              */
/* ------------------------------------------------------------------ */

static seL4_CPtr _usb_irq_slot = seL4_CapNull;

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
        int cc = cmd_disable_slot(_slot);
        put("xhci: disable slot "); put_dec(_slot);
        put(" ok="); put_dec((uint32_t)(cc == 0)); put("\n");
    }
    _slot = 0;
    _kbd_port = 0;
    _in_enum = saved_busy;
}

/* Queue one boot report transfer (OpenBSD interrupt IN single TRB). */
static void kbd_arm(void)
{
    uint32_t toggle;
    trb_t *trb = ring_produce(&_kbd_ep, &toggle);
    trb->d0 = (uint32_t)(_kbd_buf_pa & 0xffffffffu);
    trb->d1 = (uint32_t)(_kbd_buf_pa >> 32);
    trb->d2 = _kbd_mps;
    trb->d3 = XHCI_TRB_TYPE_NORMAL | XHCI_TRB_IOC | XHCI_TRB_ISP | toggle;
    mfence();
    doorbell(_slot, _kbd_ep.dci);
    _kbd_armed = true;
}

static void kbd_event(const trb_t *ev)
{
    if (!_usb_up) return;
    if (XHCI_TRB_GET_SLOT(ev->d3) != _slot) return;
    if (XHCI_TRB_GET_EP(ev->d3) != _kbd_ep.dci) return;

    uint8_t cc = (uint8_t)XHCI_TRB_GET_CODE(ev->d2);
    if (cc == XHCI_CODE_SUCCESS || cc == XHCI_CODE_SHORT_XFER) {
        hid_report(_kbd_buf);
        kbd_arm();
        return;
    }

    /* Stall/babble/transaction error: OpenBSD resets the endpoint and
     * retries.  Here the simplest reliable recovery is to drop the
     * keyboard and let hotplug re-enumerate it if the port still has
     * something connected. */
    put("xhci: kbd transfer error cc="); put_dec(cc); put("\n");
    disconnect_kbd();
}

static void usb_pump(void)
{
    if (!_hc_ready) return;

    trb_t ev;
    while (event_poll(&ev)) {
        uint8_t type = (uint8_t)XHCI_TRB_TYPE(ev.d3);
        if (type == XHCI_TRB_TYPE(XHCI_EVT_PORT_CHANGE)) {
            handle_port_change_evt(&ev);
            continue;
        }
        if (type == XHCI_TRB_TYPE(XHCI_EVT_XFER)) {
            kbd_event(&ev);
            continue;
        }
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

/* ------------------------------------------------------------------ */
/* MSI / MSI-X (seL4)                                                  */
/* ------------------------------------------------------------------ */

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

    rwr(XHCI_IMAN(0), rre(XHCI_IMAN(0)) | XHCI_IMAN_INTR_ENA);
    return 0;
}

static int msi_setup(const pci_dev_t *dev, seL4_CPtr irq_ctrl,
                     seL4_CPtr notif, seL4_CPtr slot)
{
    uint16_t cmd = pci_read16(dev->bus, dev->dev, dev->func, 0x04);
    pci_write16(dev->bus, dev->dev, dev->func, 0x04,
                (uint16_t)((cmd & ~(1u << 10)) | 0x6u));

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

    if (bir != 0 || off < 0x40 || (uint64_t)off + 16 > _mmio_len) {
        put("xhci: MSI-X table not usable in BAR0\n");
        return -1;
    }

    volatile uint8_t *msix = _mmio + off;
    *(volatile uint32_t *)(msix + 0)  = msg_addr;
    *(volatile uint32_t *)(msix + 4)  = 0;
    *(volatile uint32_t *)(msix + 8)  = msg_data;
    *(volatile uint32_t *)(msix + 12) = 0;

    uint16_t mc = pci_read16(dev->bus, dev->dev, dev->func, cap + 2);
    pci_write16(dev->bus, dev->dev, dev->func, cap + 2,
                (uint16_t)(mc | 0x8000u));
    put("xhci: MSI-X enabled (vector 0x30)\n");
    return msi_bind(dev, irq_ctrl, notif, slot);
}

/* ------------------------------------------------------------------ */
/* Controller reset / init / config (OpenBSD xhci_reset/init/config)   */
/* ------------------------------------------------------------------ */

static int xhci_reset(void)
{
    uint32_t hcr = 0;

    owr(XHCI_USBCMD, 0);             /* Halt controller */
    for (int i = 0; i < 100; i++) {
        udelay(1000);
        hcr = ore(XHCI_USBSTS) & XHCI_STS_HCH;
        if (hcr) break;
    }
    if (!hcr) {
        put("xhci: halt timeout\n");
        return -1;
    }

    owr(XHCI_USBCMD, XHCI_CMD_HCRST);
    for (int i = 0; i < 100; i++) {
        udelay(1000);
        hcr = (ore(XHCI_USBCMD) & XHCI_CMD_HCRST) |
              (ore(XHCI_USBSTS) & XHCI_STS_CNR);
        if (!hcr) break;
    }
    if (hcr) {
        put("xhci: reset timeout\n");
        return -1;
    }
    return 0;
}

static int controller_mem_init(seL4_BootInfo *bi, uint32_t hcsp2)
{
    /* Device Context Base Address Array */
    void *dcbaa = dma_page(bi, &_dcbaa_pa);
    if (dcbaa == NULL) return -1;
    _dcbaa = (uint8_t *)dcbaa;

    /* Command ring (OpenBSD XHCI_MAX_CMDS = 16 TRBs) */
    if (!ring_alloc_page(bi, &_cmd_ring, XHCI_MAX_CMDS, true, 0))
        return -1;

    /* Event ring (no link TRB) and its segment table */
    if (!ring_alloc_page(bi, &_evt_ring, XHCI_MAX_EVTS, false, 0))
        return -1;

    uint8_t *erst = dma_page(bi, &_erst_pa);
    if (erst == NULL) return -1;
    *(uint64_t *)(erst + 0) = (uint64_t)_evt_ring.pa;
    *(uint32_t *)(erst + 8) = _evt_ring.ntrb;
    *(uint32_t *)(erst + 12) = 0;

    /* Scratchpad buffers, as OpenBSD xhci_scratchpad_alloc() */
    uint32_t npage = XHCI_HCS2_SPB_MAX(hcsp2);
    put("xhci: hcs2="); put_hex(hcsp2);
    put(" scratchpads="); put_dec(npage); put("\n");
    if (npage > 0) {
        if (npage > (PAGE_SIZE / sizeof(uint64_t))) {
            put("xhci: too many scratchpads\n");
            return -1;
        }
        seL4_Word table_pa;
        uint64_t *table = dma_page(bi, &table_pa);
        if (table == NULL) {
            put("xhci: scratchpad table alloc failed\n");
            return -1;
        }
        for (uint32_t i = 0; i < npage; i++) {
            seL4_Word pg_pa;
            if (dma_page(bi, &pg_pa) == NULL) {
                put("xhci: scratchpad page alloc failed\n");
                return -1;
            }
            table[i] = (uint64_t)pg_pa;
        }
        *(uint64_t *)_dcbaa = (uint64_t)table_pa;
        put("xhci: scratchpad table "); put_hex((uint64_t)table_pa);
        put(" x"); put_dec(npage); put("\n");
    }
    return 0;
}

static void xhci_config(void)
{
    uint32_t hcr;
    uint64_t pa;

    /* MaxSlotsEn */
    hcr = ore(XHCI_CONFIG) & ~XHCI_CONFIG_SLOTS_MASK;
    owr(XHCI_CONFIG, hcr | _max_slots);

    /* DCBAAP: LO then HI, exactly like OpenBSD */
    pa = (uint64_t)_dcbaa_pa;
    owr(XHCI_DCBAAP_LO, (uint32_t)pa);
    owr(XHCI_DCBAAP_HI, (uint32_t)(pa >> 32));

    /* CRCR: LO | RCS, then HI.  No 64-bit store, no command stop. */
    pa = (uint64_t)_cmd_ring.pa;
    owr(XHCI_CRCR_LO, (uint32_t)pa | XHCI_CRCR_LO_RCS);
    owr(XHCI_CRCR_HI, (uint32_t)(pa >> 32));

    /* One event ring */
    rwr(XHCI_ERSTSZ(0), 1);
    pa = (uint64_t)_erst_pa;
    rwr(XHCI_ERSTBA_LO(0), (uint32_t)pa);
    rwr(XHCI_ERSTBA_HI(0), (uint32_t)(pa >> 32));
    pa = (uint64_t)_evt_ring.pa;
    rwr(XHCI_ERDP_LO(0), (uint32_t)pa);
    rwr(XHCI_ERDP_HI(0), (uint32_t)(pa >> 32));

    /* Interrupts + default moderation + start, same order as OpenBSD */
    hcr = rre(XHCI_IMAN(0));
    rwr(XHCI_IMAN(0), hcr | XHCI_IMAN_INTR_ENA);
    rwr(XHCI_IMOD(0), XHCI_IMOD_DEFAULT);
    owr(XHCI_USBCMD, XHCI_CMD_INTE | XHCI_CMD_RS);
    mfence();

    put("xhci: config slots="); put_dec(_max_slots);
    put(" dcbaap="); put_hex(((uint64_t)ore(XHCI_DCBAAP_HI) << 32) | ore(XHCI_DCBAAP_LO));
    put(" crcr="); put_hex(((uint64_t)ore(XHCI_CRCR_HI) << 32) | ore(XHCI_CRCR_LO));
    put(" erstsz="); put_hex(rre(XHCI_ERSTSZ(0)));
    put(" erdp="); put_hex(((uint64_t)rre(XHCI_ERDP_HI(0)) << 32) | rre(XHCI_ERDP_LO(0)));
    put(" usbcmd="); put_hex(ore(XHCI_USBCMD));
    put(" usbsts="); put_hex(ore(XHCI_USBSTS));
    put("\n");
}

/* OpenBSD root hub SET_FEATURE UHF_PORT_POWER: power every root port. */
static void ports_power_on(void)
{
    bool changed = false;
    for (uint8_t p = 1; p <= _max_ports; p++) {
        uint32_t v = ore(XHCI_PORTSC(p)) & ~XHCI_PS_CLEAR;
        if (!(v & XHCI_PS_PP)) {
            owr(XHCI_PORTSC(p), v | XHCI_PS_PP);
            changed = true;
        }
    }
    if (changed) {
        put("xhci: port power on, waiting 20 ms\n");
        udelay(20000);
    }
}

/* ------------------------------------------------------------------ */
/* Port reset (OpenBSD root hub port reset + hubd wait)                */
/* ------------------------------------------------------------------ */

static int port_reset(uint8_t port, uint8_t *out_speed)
{
    uint8_t spd = 0;

    for (int attempt = 1; attempt <= 3; attempt++) {
        if (_usb_deadline != 0 && rdtsc() >= _usb_deadline) return -1;
        uint32_t s = ore(XHCI_PORTSC(port));
        put("xhci: port "); put_dec(port);
        put(" reset attempt "); put_dec((uint32_t)attempt);
        put(" portsc="); put_hex(s); put("\n");
        if ((s & XHCI_PS_CCS) == 0) return -1;

        /* OpenBSD xhci_root_ctrl_start: v = read & ~PS_CLEAR;
         * write(v | PS_PR).  Never write PED back as 1. */
        uint32_t v = s & ~XHCI_PS_CLEAR;
        owr(XHCI_PORTSC(port), v | XHCI_PS_PR);

        bool pr_done = false;
        uint64_t deadline = usb_deadline(300000);
        while (rdtsc() < deadline) {
            s = ore(XHCI_PORTSC(port));
            if ((s & XHCI_PS_PRC) != 0 ||
                ((s & XHCI_PS_PR) == 0 && XHCI_PS_SPEED(s) != 0)) {
                pr_done = true;
                spd = (uint8_t)XHCI_PS_SPEED(s);
                put("xhci: port "); put_dec(port);
                put(" reset done portsc="); put_hex(s);
                put(" speed="); put_dec(spd); put("\n");
                break;
            }
            __asm__ volatile("pause");
        }
        if (!pr_done) continue;

        /* CLEAR_PORT_FEATURE C_PORT_RESET */
        v = ore(XHCI_PORTSC(port)) & ~XHCI_PS_CLEAR;
        owr(XHCI_PORTSC(port), v | XHCI_PS_PRC);

        /* Wait for PR to deassert */
        deadline = usb_deadline(100000);
        while ((ore(XHCI_PORTSC(port)) & XHCI_PS_PR) != 0 &&
               rdtsc() < deadline) {
            __asm__ volatile("pause");
        }
        s = ore(XHCI_PORTSC(port));
        if (s & XHCI_PS_PR) {
            put("xhci: port "); put_dec(port);
            put(" PR stuck, portsc="); put_hex(s); put("\n");
            continue;
        }

        /* Port must be connected and enabled; USB3 needs link state U0. */
        deadline = usb_deadline(500000);
        int logged = 0;
        bool ready = false;
        while (rdtsc() < deadline) {
            s = ore(XHCI_PORTSC(port));
            uint8_t cur = (uint8_t)XHCI_PS_SPEED(s);
            if (cur >= 1 && cur <= 5) spd = cur;
            bool link_ok = (spd < XHCI_SPEED_SUPER) ||
                           (XHCI_PS_GET_PLS(s) == 0);
            if ((s & (XHCI_PS_CCS | XHCI_PS_PED)) ==
                (XHCI_PS_CCS | XHCI_PS_PED) && link_ok) {
                ready = true;
                break;
            }
            if (attempt == 1 && logged++ < 6) {
                put("xhci: port "); put_dec(port);
                put(" sample="); put_dec((uint32_t)logged);
                put(" portsc="); put_hex(s);
                put(" spd="); put_dec(spd); put("\n");
            }
            if (spd >= XHCI_SPEED_SUPER && XHCI_PS_GET_PLS(s) == 4) {
                put("xhci: port "); put_dec(port);
                put(" link disabled, USB2 companion expected\n");
                break;
            }
            udelay(1000);
        }
        if (!ready) {
            put("xhci: port "); put_dec(port);
            put(" not ready after attempt "); put_dec((uint32_t)attempt);
            put(" portsc="); put_hex(s); put("\n");
            port_ack_changes(port, ore(XHCI_PORTSC(port)));
            continue;
        }

        /* Let the link settle (USB2 chirp fallback), then re-read. */
        udelay(20000);
        s = ore(XHCI_PORTSC(port));
        uint8_t fs = (uint8_t)XHCI_PS_SPEED(s);
        bool still = ((s & (XHCI_PS_CCS | XHCI_PS_PED)) ==
                      (XHCI_PS_CCS | XHCI_PS_PED)) &&
                     fs >= 1 && fs <= 5 &&
                     (fs < XHCI_SPEED_SUPER || XHCI_PS_GET_PLS(s) == 0);
        if (still) {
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
        port_ack_changes(port, ore(XHCI_PORTSC(port)));
    }
    return -1;
}

/* ------------------------------------------------------------------ */
/* Descriptors and HID keyboard lookup                                 */
/* ------------------------------------------------------------------ */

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

        if (type == 0x04 && len >= 9) {
            cur_iface  = cfg[i + 2];
            uint8_t cls  = cfg[i + 5];
            uint8_t sub  = cfg[i + 6];
            uint8_t prt  = cfg[i + 7];
            cur_is_kbd = (cls == 3 && sub == 1 && prt == want_proto);
        } else if (type == 0x05 && len >= 7 && cur_is_kbd) {
            uint8_t addr = cfg[i + 2];
            uint8_t attr = cfg[i + 3] & 0x03;
            uint16_t mps = (uint16_t)(cfg[i + 4] | (cfg[i + 5] << 8)) & 0x7ff;
            uint8_t ivl  = cfg[i + 6];
            if (attr == 3 && (addr & 0x80)) {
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
/* Enumeration (OpenBSD xhci_pipe_open/pipe_init/setaddr flow)         */
/* ------------------------------------------------------------------ */

static int enumerate_port(seL4_BootInfo *bi, uint8_t port)
{
    trb_t ev;
    int ret = -1;
    _in_enum = true;
    _usb_up = false;
    _kbd_armed = false;
    _kbd_port = 0;
    _slot = 0;

    if (port_reset(port, &_speed) != 0) {
        put("xhci: port reset failed\n");
        goto fail;
    }
    put("xhci: port ready for slot, speed="); put_dec(_speed);
    put(" portsc="); put_hex(ore(XHCI_PORTSC(port)));
    put("\n");

    /* --- Enable Slot (OpenBSD xhci_cmd_slot_control(enable=1)) --- */
    if (cmd_enable_slot(&_slot) != 0) {
        put("xhci: enable slot failed\n");
        goto fail;
    }
    if (_slot == 0 || _slot > _max_slots) {
        put("xhci: bad slot id="); put_dec(_slot); put("\n");
        goto fail;
    }
    put("xhci: slot="); put_dec(_slot); put("\n");

    /* --- Contexts and EP0 ring (allocated once, reused on reconnect) --- */
    if (_dev_ctx == NULL) _dev_ctx = dma_page(bi, &_dev_ctx_pa);
    if (_in_ctx  == NULL) _in_ctx  = dma_page(bi, &_in_ctx_pa);
    if (_dev_ctx == NULL || _in_ctx == NULL) {
        put("xhci: ctx alloc failed\n");
        goto fail;
    }
    memset(_dev_ctx, 0, PAGE_SIZE);
    *(uint64_t *)(_dcbaa + _slot * 8) = (uint64_t)_dev_ctx_pa;

    if (!ring_alloc_page(bi, &_ep0, XHCI_MAX_XFER, true, 1)) {
        put("xhci: ep0 ring failed\n");
        goto fail;
    }
    if (_data_buf == NULL) _data_buf = dma_page(bi, &_data_pa);
    if (_data_buf == NULL) {
        put("xhci: buf alloc failed\n");
        goto fail;
    }

    _ep0_mps = ep0_mps_for(_speed);

    /* OpenBSD xhci_pipe_init: Address Device with BSR=1 puts the slot in
     * DEFAULT state (address 0) so the device descriptor can be read.
     * Low/Full-speed devices reject SET_ADDRESS (BSR=0) before that. */
    in_ctx_clear();
    slot_ctx_set(_in_ctx, in_slot_off(), _speed, port, 1);
    ep_ctx_set(_in_ctx, in_ep_off(1), 4 /*control IN*/, _ep0_mps,
               0, 3, 0, xhci_get_txinfo(0, _ep0_mps),
               (uint64_t)_ep0.pa | 1u);
    in_ctx_add(0);
    in_ctx_add(1);

    if (cmd_address_device(_slot, _in_ctx_pa, true) != 0) {
        put("xhci: address device (bsr=1) failed\n");
        goto fail;
    }
    put("xhci: addressed (default state, bsr=1)\n");

    /* --- Device descriptor: first 8 bytes to learn bMaxPacketSize0 --- */
    memset(_data_buf, 0, PAGE_SIZE);
    if (get_descriptor(0x01, 0, 8) != 0) {
        put("xhci: get device desc8 failed\n");
        goto fail;
    }
    uint8_t mps0 = _data_buf[7];
    put("xhci: mps0="); put_dec(mps0); put("\n");
    if (mps0 >= 8 && mps0 <= 64 && (mps0 & (mps0 - 1)) == 0)
        _ep0_mps = mps0;

    /* OpenBSD xhci_setaddr: rebuild context with the real EP0 MPS and
     * issue Address Device with BSR=0 (DEFAULT -> ADDRESSED). */
    in_ctx_clear();
    slot_ctx_set(_in_ctx, in_slot_off(), _speed, port, 1);
    ep_ctx_set(_in_ctx, in_ep_off(1), 4, _ep0_mps,
               0, 3, 0, xhci_get_txinfo(0, _ep0_mps),
               (uint64_t)_ep0.pa | 1u);
    in_ctx_add(0);
    in_ctx_add(1);

    if (cmd_address_device(_slot, _in_ctx_pa, false) != 0) {
        put("xhci: address device (bsr=0) failed\n");
        goto fail;
    }
    put("xhci: addressed\n");

    /* --- Full device descriptor --- */
    memset(_data_buf, 0, PAGE_SIZE);
    if (get_descriptor(0x01, 0, 18) != 0) {
        put("xhci: get device desc failed\n");
        goto fail;
    }
    put("xhci: dev vid=");
    put_hex((uint64_t)(_data_buf[8] | (_data_buf[9] << 8)));
    put(" pid=");
    put_hex((uint64_t)(_data_buf[10] | (_data_buf[11] << 8)));
    put(" mps0="); put_dec(_data_buf[7]);
    put(" usb="); put_hex((uint64_t)(_data_buf[2] | (_data_buf[3] << 8)));
    put(" cls="); put_dec(_data_buf[4]);
    put("\n");

    /* --- Configuration descriptor --- */
    memset(_data_buf, 0, PAGE_SIZE);
    if (get_descriptor(0x02, 0, 9) != 0) {
        put("xhci: get cfg hdr failed\n");
        goto fail;
    }
    uint16_t total = (uint16_t)(_data_buf[2] | (_data_buf[3] << 8));
    if (total < 9 || total > 4096) {
        put("xhci: bad cfg length total="); put_hex(total);
        put(" hdr=");
        for (int i = 0; i < 9; i++) {
            put_hex(_data_buf[i]);
            if (i != 8) put(":");
        }
        put("\n");
        goto fail;
    }
    memset(_data_buf, 0, PAGE_SIZE);
    if (get_descriptor(0x02, 0, total) != 0) {
        put("xhci: get cfg failed\n");
        goto fail;
    }
    put("xhci: cfg total="); put_dec(total);
    put(" ifaces="); put_dec(_data_buf[4]); put("\n");
    dump_interfaces(_data_buf, total);

    uint8_t  kbd_ep_addr = 0;
    uint16_t kbd_mps = 0;
    uint8_t  kbd_ivl = 0;
    int iface = find_boot_keyboard(_data_buf, total,
                                   &kbd_ep_addr, &kbd_mps, &kbd_ivl, 1);
    if (iface < 0) {
        iface = find_boot_keyboard(_data_buf, total,
                                   &kbd_ep_addr, &kbd_mps, &kbd_ivl, 0);
    }
    if (iface < 0) {
        put("xhci: no HID boot keyboard\n");
        ret = -2;       /* enumerated fine, just not a boot keyboard */
        goto fail;
    }
    put("xhci: kbd iface="); put_dec((uint32_t)iface);
    put(" ep="); put_hex(kbd_ep_addr);
    put(" mps="); put_dec(kbd_mps);
    put(" ivl="); put_dec(kbd_ivl);
    put("\n");

    /* --- SET_CONFIGURATION --- */
    if (ctrl_xfer(0x00, 0x09, 1, 0, 0) != 0) {
        put("xhci: set config failed\n");
        goto fail;
    }

    /* --- HID SET_PROTOCOL(boot) --- */
    ctrl_xfer(0x21, 0x0B, 0, (uint16_t)iface, 0);

    /* --- Interrupt IN endpoint (OpenBSD xhci_context_setup) --- */
    _kbd_mps = kbd_mps;
    if (_kbd_buf == NULL) _kbd_buf = dma_page(bi, &_kbd_buf_pa);
    if (_kbd_buf == NULL) {
        put("xhci: kbd buf failed\n");
        goto fail;
    }
    memset(_kbd_buf, 0, 8);

    uint8_t dci = dci_of(kbd_ep_addr);
    if (!ring_alloc_page(bi, &_kbd_ep, XHCI_MAX_XFER, true, dci)) {
        put("xhci: kbd ring failed\n");
        goto fail;
    }

    uint8_t interval = xhci_pipe_interval(_speed, 3 /*interrupt*/, kbd_ivl);
    uint8_t maxb     = xhci_pipe_maxburst(_speed, 3, _kbd_mps);
    uint32_t txinfo  = xhci_get_txinfo(3, _kbd_mps);

    in_ctx_clear();
    slot_ctx_set(_in_ctx, in_slot_off(), _speed, port, dci);
    ep_ctx_set(_in_ctx, in_ep_off(dci), 7 /*interrupt IN*/, _kbd_mps,
               maxb, 3, interval, txinfo, (uint64_t)_kbd_ep.pa | 1u);
    in_ctx_add(0);
    in_ctx_add(dci);

    if (cmd_config_ep(_slot, _in_ctx_pa) != 0) {
        put("xhci: configure ep failed\n");
        goto fail;
    }

    put("xhci: keyboard armed (dci="); put_dec(dci); put(")\n");
    _kbd_port = port;
    _kbd_head = _kbd_tail = 0;
    memset(_prev_keys, 0, sizeof _prev_keys);
    _prev_mod = 0;
    _usb_up = true;
    {
        trb_t e2;
        while (event_poll(&e2)) {
            uint8_t t = (uint8_t)XHCI_TRB_TYPE(e2.d3);
            if (t == XHCI_TRB_TYPE(XHCI_EVT_PORT_CHANGE))
                handle_port_change_evt(&e2);
        }
    }
    kbd_arm();
    _in_enum = false;
    return 0;

fail:
    _usb_up = false;
    _kbd_armed = false;
    _kbd_port = 0;
    if (_slot != 0) {
        int dcc = cmd_disable_slot(_slot);
        put("xhci: disable slot "); put_dec(_slot);
        put(" ok="); put_dec((uint32_t)(dcc == 0)); put("\n");
    }
    _slot = 0;
    _in_enum = false;
    return ret;
}

/* ------------------------------------------------------------------ */
/* Hotplug                                                             */
/* ------------------------------------------------------------------ */

static void snapshot_ports(void)
{
    for (uint8_t p = 1; p <= _max_ports; p++) {
        uint32_t st = ore(XHCI_PORTSC(p));
        bool ccs = (st & XHCI_PS_CCS) != 0;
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
            uint32_t st = ore(XHCI_PORTSC(p));
            if ((st & XHCI_PS_CCS) == 0) continue;
            uint8_t spd = (uint8_t)XHCI_PS_SPEED(st);
            if ((spd < XHCI_SPEED_SUPER) != (phase == 0)) continue;
            if (_port_fails[p] >= HOTPLUG_MAX_FAILS) continue;
            if (rdtsc() < _port_next_try[p]) continue;

            put("xhci: hotplug probe port "); put_dec(p); put("\n");
            _port_fails[p]++;
            _usb_deadline = us_deadline(3000000);
            int r = enumerate_port(_bi, p);
            _usb_deadline = 0;
            if (r == 0) {
                _port_fails[p] = 0;
                _port_next_try[p] = 0;
                put("xhci: hotplug keyboard ready on port ");
                put_dec(p); put("\n");
                return;
            }
            if (r == -2) {
                put("xhci: port "); put_dec(p);
                put(" is not a boot keyboard, waiting for replug\n");
                _port_fails[p] = HOTPLUG_MAX_FAILS;
            } else {
                _port_next_try[p] = us_deadline(1000000);
            }
        }
    }
}

static void hotplug_poll(void)
{
    if (!_hc_ready || _in_enum) return;
    _hotplug_due = false;

    bool kbd_ok = false;
    for (uint8_t p = 1; p <= _max_ports; p++) {
        uint32_t st = ore(XHCI_PORTSC(p));
        if (st & XHCI_PS_CHANGE) port_ack_changes(p, st);
        bool ccs = (st & XHCI_PS_CCS) != 0;
        if (ccs != _port_ccs[p]) {
            _port_ccs[p] = ccs;
            _port_fails[p] = 0;
            _port_next_try[p] = 0;
            if (!ccs && _usb_up && p == _kbd_port) disconnect_kbd();
        }
        if (_usb_up && p == _kbd_port &&
            (st & (XHCI_PS_CCS | XHCI_PS_PED)) ==
            (XHCI_PS_CCS | XHCI_PS_PED))
            kbd_ok = true;
    }

    if (_usb_up) {
        if (!kbd_ok && _kbd_port != 0) disconnect_kbd();
        return;
    }
    hotplug_scan();
}

/* ------------------------------------------------------------------ */
/* Controller probe and boot scan                                      */
/* ------------------------------------------------------------------ */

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

    put("xhci: mmio va="); put_hex(XHCI_VA);
    put(" bar0="); put_hex(dev->bar0_paddr);
    put(" cmd="); put_hex(pci_read16(dev->bus, dev->dev, dev->func, 0x04));
    put(" [0]="); put_hex(rd32(0x00));
    put(" [4]="); put_hex(rd32(0x04));
    put(" [10]="); put_hex(rd32(0x10));
    put(" [14]="); put_hex(rd32(0x14));
    put(" [18]="); put_hex(rd32(0x18));
    put("\n");

    /* OpenBSD xhci_init: capability registers */
    uint8_t  caplen = *(volatile uint8_t *)(_mmio + XHCI_CAPLENGTH);
    uint16_t version = *(volatile uint16_t *)(_mmio + XHCI_HCIVERSION);
    uint32_t hcsp1 = rd32(XHCI_HCSPARAMS1);
    uint32_t hcsp2 = rd32(XHCI_HCSPARAMS2);
    uint32_t hcc   = rd32(XHCI_HCCPARAMS);

    _max_slots  = XHCI_HCS1_DEVSLOT_MAX(hcsp1);
    _max_ports  = XHCI_HCS1_N_PORTS(hcsp1);
    _ctx_stride = XHCI_HCC_CSZ(hcc) ? 64 : 32;
    _hccparams  = hcc;
    _op_base    = caplen;
    _rt_base    = rd32(XHCI_RTSOFF);
    _db_base    = rd32(XHCI_DBOFF);

    put("xhci: version="); put_hex(version);
    put(" caplen="); put_dec(caplen);
    put(" op="); put_hex(_op_base);
    put(" rt="); put_hex(_rt_base);
    put(" db="); put_hex(_db_base);
    put("\n");
    put("xhci: slots="); put_dec(_max_slots);
    put(" ports="); put_dec(_max_ports);
    put(" ctx="); put_dec(_ctx_stride);
    put(" hccp1="); put_hex(hcc);
    put(" ppc="); put_dec((hcc >> 3) & 1u);
    put("\n");

    if (_max_slots == 0 || _max_ports == 0) {
        put("xhci: implausible capabilities\n");
        return -1;
    }
    if (rd32(_op_base + XHCI_USBSTS) == 0xffffffffu) {
        put("xhci: controller not accessible\n");
        return -1;
    }

    if (xhci_reset() != 0) {
        put("xhci: reset failed\n");
        return -1;
    }
    put("xhci: reset ok\n");

    if (controller_mem_init(bi, hcsp2) != 0) {
        put("xhci: memory init failed\n");
        return -1;
    }

    /* Bind MSI before enabling interrupts in xhci_config(). */
    if (msi_setup(dev, irq_ctrl, notif, irq_slot) != 0) {
        put("xhci: continuing with event polling only\n");
    }

    xhci_config();

    /* OpenBSD relies on the command ring working without checking CRCR;
     * a No-Op proves the ring is alive before we start enumerating. */
    if (cmd_noop() != 0) {
        dump_controller_state("noop failed");
        put("xhci: command ring unusable on this controller\n");
        return -1;
    }
    put("xhci: noop ok\n");

    _hc_ready = true;
    ports_power_on();

    /* Boot scan: 3 short rounds, USB2/unknown-speed ports before
     * SuperSpeed companion ports, max 2 attempts per port.  Each port
     * attempt gets its own 2.5 s budget so a slow non-keyboard device
     * cannot eat the whole global deadline before later ports are seen. */
    uint8_t scan_tries[256];
    memset(scan_tries, 0, sizeof scan_tries);
    uint64_t boot_dl = _usb_deadline;
    for (int round = 0; round < 3; round++) {
        if (rdtsc() >= boot_dl) {
            put("xhci: init deadline reached, starting without keyboard\n");
            goto scan_done;
        }

        uint32_t hcst = ore(XHCI_USBSTS);
        if ((hcst & XHCI_STS_HCH) || (hcst & XHCI_STS_HSE)) {
            put("xhci: controller died during scan (usbsts=");
            put_hex(hcst);
            put(" hch="); put_dec((hcst & XHCI_STS_HCH) ? 1 : 0);
            put(" hse="); put_dec((hcst & XHCI_STS_HSE) ? 1 : 0);
            put("), abandoning USB\n");
            _hc_ready = false;
            return -1;
        }

        if (round != 0) udelay(100000);

        for (int phase = 0; phase < 2; phase++) {
            for (uint8_t p = 1; p <= _max_ports; p++) {
                if (rdtsc() >= boot_dl) {
                    put("xhci: init deadline reached, starting without keyboard\n");
                    goto scan_done;
                }
                uint32_t st = ore(XHCI_PORTSC(p));
                uint8_t spd = (uint8_t)XHCI_PS_SPEED(st);
                bool usb2 = spd < XHCI_SPEED_SUPER;

                if (round == 0 && phase == 0) {
                    put("xhci: scan port "); put_dec(p);
                    put(" portsc="); put_hex(st);
                    put(" speed="); put_dec(spd); put("\n");
                }
                if ((st & XHCI_PS_CCS) == 0) continue;
                if (usb2 != (phase == 0)) continue;
                if (scan_tries[p] >= 2) continue;
                scan_tries[p]++;

                put("xhci: probing port "); put_dec(p);
                put(" (round "); put_dec((uint32_t)round); put(")\n");
                _usb_deadline = us_deadline(2500000);
                int r = enumerate_port(bi, p);
                _usb_deadline = boot_dl;
                if (r == 0) {
                    _port_fails[p] = 0;
                    _port_next_try[p] = 0;
                    _port_ccs[p] = true;
                    snapshot_ports();
                    return 0;
                }
                if (r == -2) {
                    /* Real device, just not a boot keyboard: don't waste
                     * retry rounds on it; hotplug will retry on replug. */
                    scan_tries[p] = 2;
                    _port_fails[p] = HOTPLUG_MAX_FAILS;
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
    put("xhci: built " __DATE__ " " __TIME__ "\n");
    put("xhci: tsc_hz="); put_dec(_tsc_hz ? (_tsc_hz / 1000000ULL) : 0);
    put(" MHz\n");
    _usb_deadline = us_deadline(10000000);
    if (!pci_init(bi)) { put("xhci: pci_init failed\n"); return -1; }

    pci_dev_t dev;
    for (int i = 0; pci_find_xhci_nth(i, &dev); i++) {
        put("xhci: trying controller "); put_dec((uint32_t)i + 1); put("\n");
        if (init_controller(bi, &dev, irq_ctrl, notif, irq_slot) == 0) {
            if (_usb_up)
                put("xhci: ===== USB init OK, keyboard armed =====\n");
            else
                put("xhci: ===== USB init OK, waiting for keyboard (hotplug) =====\n");
            _usb_deadline = 0;
            _next_hotplug = us_deadline(HOTPLUG_POLL_US);
            return 0;
        }
        put("xhci: controller failed, trying next\n");
        _usb_up = false;
        _kbd_armed = false;
        _hc_ready = false;
    }
    _usb_deadline = 0;
    put("xhci: ===== USB init FAILED, booting without keyboard =====\n");
    return -1;
}

seL4_CPtr ferrix_usb_irq_slot(void) { return _usb_irq_slot; }
