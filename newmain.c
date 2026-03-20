
#include <xc.h>
#include <stdint.h>
#include <string.h>

#include "CONFIG.h"
#include "DELAY.h"
#include "SPI.h"
#include "ILI9341.h"
#include "FONT.h"
#include "BROWSER_UI.h"
#define Pixel UI_DrawPixel
#include "ICON.h"
#include "AUDIO_ICONS.h"
#include "USB_MSC_BARE.h"
#include "FS_GENERIC.h"
#include "JPEG.h"
#undef Pixel
#include "adc.h"

#define HEADER_H              24u
#define FOOTER_H              18u
#define LIST_TOP              28u
#define ROW_H                 34u
#define LIST_VIEW_H           (UI_LCD_H - LIST_TOP - FOOTER_H)
#define SCROLLBAR_W           14u
#define LIST_DRAW_W           (UI_LCD_W - SCROLLBAR_W)
#define BROWSER_WINDOW_LEAD      96u
#define TAP_MOVE_TH             16u
#define SWIPE_IMAGE_TH          40u
#define BROWSER_INERTIA_MIN_Q8  128l
#define BROWSER_INERTIA_STOP_Q8 12l
#define BROWSER_SEARCH_TERM_MAX VFS_SEARCH_LEN
#define BROWSER_VEL_Q8_MAX      262144l
#define BROWSER_THROW_Q8_MAX    524288l

/* Default display/touch orientation for this board */
#define TOUCH_DEF_SWAP_XY     1u
#define TOUCH_DEF_INVERT_X    1u
#define TOUCH_DEF_INVERT_Y    0u

/* Default raw ADC calibration used until a saved calibration exists */
#define TOUCH_DEF_RAW_X_MIN   480u
#define TOUCH_DEF_RAW_X_MAX   3760u
#define TOUCH_DEF_RAW_Y_MIN   440u
#define TOUCH_DEF_RAW_Y_MAX   3720u

/* Touch calibration stored in a dedicated Boot Flash page.
   PIC32MZ2048EFM100 has separate Boot Flash, so keep this out of Program Flash. */
#define TOUCH_CAL_FLASH_PAGE_VADDR   0x9FC10000u
#define TOUCH_CAL_FLASH_PAGE_UVADDR  0xBFC10000u
#define TOUCH_CAL_ROW_SIZE           2048u
#define TOUCH_CAL_PAGE_SIZE          16384u
#define TOUCH_CAL_SLOT0_VADDR        (TOUCH_CAL_FLASH_PAGE_VADDR + 0u)
#define TOUCH_CAL_SLOT1_VADDR        (TOUCH_CAL_FLASH_PAGE_VADDR + TOUCH_CAL_ROW_SIZE)
#define TOUCH_CAL_SLOT0_UVADDR       (TOUCH_CAL_FLASH_PAGE_UVADDR + 0u)
#define TOUCH_CAL_SLOT1_UVADDR       (TOUCH_CAL_FLASH_PAGE_UVADDR + TOUCH_CAL_ROW_SIZE)
#define TOUCH_CAL_FLASH_BOOT_START_PA 0x1FC00000u
#define TOUCH_CAL_FLASH_BOOT_END_PA   0x1FC33FFFu
#define TOUCH_CAL_NVMBPB_REG          (*(volatile unsigned int *)0xBF800690u)
#define TOUCH_CAL_MAGIC              0x5443414Cu
#define TOUCH_CAL_VERSION            0x00010008u
#define TOUCH_CAL_FLAG_SWAP   0x0001u
#define TOUCH_CAL_FLAG_INVX   0x0002u
#define TOUCH_CAL_FLAG_INVY   0x0004u
#define TOUCH_CAL_Y_NODES     6u

static const unsigned int g_touch_cal_scr_y[TOUCH_CAL_Y_NODES] = {8u, 52u, 96u, 143u, 187u, 231u};

static unsigned long long Address;
static unsigned long long Directory_Stack[16];
static unsigned char Directory_Depth = 0u;
static unsigned int Number_Of_Files_Indirectory = 0u;
static unsigned int x = 1u;
static unsigned int browser_top = 1u;
static unsigned int print = 0u;
static unsigned char last_file_message = 0u;
static unsigned long scroll_pos_px = 0ul;
static unsigned char g_browser_chrome_drawn = 0u;
static unsigned char g_browser_footer_mode = 0xFFu;
static char g_browser_search_text[BROWSER_SEARCH_TERM_MAX + 1u];
static unsigned char g_browser_skip_release_tap = 0u;

static unsigned char Touch_ReadPoint(unsigned int *tx,unsigned int *ty);
static void UI_DrawFooter(const unsigned char *msg);
static void Browser_SearchScreen(void);
static unsigned int Browser_Total_Items(void);
static unsigned char Browser_Has_Back_Row(void);
static unsigned char Browser_Is_Back_Row(unsigned int row);
static unsigned int Browser_Row_To_Entry(unsigned int row);
static unsigned int Browser_Row_To_GlobalOrdinal(unsigned int row);
static void Browser_Clamp_Scroll(void);
static void Browser_Ensure_Selection_Visible(void);
static void Browser_EnsureWindowForVisibleRange(void);
static void Browser_ScrollbarJumpToY(unsigned int ty);
static void Browser_DrawScrollbar(void);

#define PLAYER_SHARED_MOD_SAMPLE_BYTES   262144ul
#define PLAYER_SHARED_MOD_PAT_BYTES       16384ul
#define PLAYER_SHARED_MP3_STREAM_BYTES    65536u
#define PLAYER_SHARED_MP3_PCM_SAMPLES    (1152u * 6u * 2u)
#define PLAYER_MEM_OWNER_NONE              0u
#define PLAYER_MEM_OWNER_MP3               1u
#define PLAYER_MEM_OWNER_MOD               2u

typedef union
{
    signed char mod_sample_pool[PLAYER_SHARED_MOD_SAMPLE_BYTES];
    unsigned char mp3_stream[PLAYER_SHARED_MP3_STREAM_BYTES];
} PLAYER_SHARED_BIG_MEM;

typedef union
{
    unsigned char mod_pat_cache[PLAYER_SHARED_MOD_PAT_BYTES];
    signed short mp3_pcm[PLAYER_SHARED_MP3_PCM_SAMPLES];
} PLAYER_SHARED_SMALL_MEM;

static PLAYER_SHARED_BIG_MEM g_player_shared_big __attribute__((aligned(16)));
static PLAYER_SHARED_SMALL_MEM g_player_shared_small __attribute__((aligned(16)));
static unsigned char g_player_shared_owner = PLAYER_MEM_OWNER_NONE;

static unsigned char PlayerSharedAcquire(unsigned char owner)
{
    if((owner == PLAYER_MEM_OWNER_NONE) || (owner == g_player_shared_owner))
    {
        if(owner != PLAYER_MEM_OWNER_NONE) g_player_shared_owner = owner;
        return 1u;
    }
    if(g_player_shared_owner != PLAYER_MEM_OWNER_NONE)
    {
        return 0u;
    }
    g_player_shared_owner = owner;
    return 1u;
}

static void PlayerSharedRelease(unsigned char owner)
{
    if((owner == PLAYER_MEM_OWNER_NONE) || (g_player_shared_owner == owner))
    {
        g_player_shared_owner = PLAYER_MEM_OWNER_NONE;
    }
}

#include "MOD_PLAYER.h"
#include "AUDIO_FILE_PLAYER.h"

typedef struct
{
    unsigned int magic;
    unsigned int version;
    unsigned int raw_x_min;
    unsigned int raw_x_max;
    unsigned int raw_y_node[TOUCH_CAL_Y_NODES];
    unsigned int flags;
    unsigned int reserved;
    unsigned int checksum;
} TOUCH_CAL_STORE;

typedef struct
{
    unsigned int sx;
    unsigned int sy;
    unsigned int rx;
    unsigned int ry;
} TOUCH_CAL_POINT;

static TOUCH_CAL_STORE g_touch_cal;
static unsigned char g_touch_cal_valid = 0u;
static unsigned int __attribute__((coherent, aligned(16))) g_touch_cal_rowbuf[TOUCH_CAL_ROW_SIZE/4u];
static unsigned int __attribute__((coherent, aligned(16))) g_touch_cal_rowbuf2[TOUCH_CAL_ROW_SIZE/4u];

static unsigned int TouchCal_Checksum(const volatile TOUCH_CAL_STORE *cfg);
static unsigned char TouchCal_Load(void);
static unsigned char TouchCal_Save(void);
static void Touch_MapRaw(unsigned int raw_x,unsigned int raw_y,unsigned int *tx,unsigned int *ty);
static unsigned char TouchCal_StartupRequest(void);
static unsigned char TouchCal_Run(void);

static int abs_i(int v)
{
    if(v < 0) return -v;
    return v;
}


static unsigned int absdiff_u(unsigned int a,unsigned int b)
{
    if(a >= b) return a - b;
    return b - a;
}

static long Browser_ClampVelocityQ8(long v)
{
    if(v > BROWSER_VEL_Q8_MAX) return BROWSER_VEL_Q8_MAX;
    if(v < -BROWSER_VEL_Q8_MAX) return -BROWSER_VEL_Q8_MAX;
    return v;
}

static long Browser_ClampThrowQ8(long v)
{
    if(v > BROWSER_THROW_Q8_MAX) return BROWSER_THROW_Q8_MAX;
    if(v < -BROWSER_THROW_Q8_MAX) return -BROWSER_THROW_Q8_MAX;
    return v;
}

static unsigned char Browser_SameDirection(long a,long b)
{
    if((a > 0l) && (b > 0l)) return 1u;
    if((a < 0l) && (b < 0l)) return 1u;
    return 0u;
}

static long Browser_DragGainQ8(unsigned int abs_dy)
{
    if(abs_dy >= 120u) return 5632l;
    if(abs_dy >= 96u)  return 4608l;
    if(abs_dy >= 72u)  return 3584l;
    if(abs_dy >= 56u)  return 2816l;
    if(abs_dy >= 40u)  return 2048l;
    if(abs_dy >= 28u)  return 1408l;
    if(abs_dy >= 18u)  return 896l;
    if(abs_dy >= 10u)  return 576l;
    return 256l;
}

static long Browser_FlingGainQ8(unsigned int abs_dy)
{
    if(abs_dy >= 120u) return 8192l;
    if(abs_dy >= 96u)  return 7168l;
    if(abs_dy >= 72u)  return 6144l;
    if(abs_dy >= 56u)  return 5120l;
    if(abs_dy >= 40u)  return 4096l;
    if(abs_dy >= 28u)  return 3072l;
    if(abs_dy >= 18u)  return 2048l;
    if(abs_dy >= 10u)  return 1152l;
    return 448l;
}

static long Browser_LongSwipeBoostQ8(unsigned int travel_px)
{
    if(travel_px >= 1600u) return 2048l;
    if(travel_px >= 1200u) return 1792l;
    if(travel_px >= 900u)  return 1536l;
    if(travel_px >= 640u)  return 1280l;
    if(travel_px >= 420u)  return 1024l;
    if(travel_px >= 260u)  return 768l;
    if(travel_px >= 120u)  return 512l;
    return 256l;
}

static long Browser_ContinuousSwipeBoostQ8(long accum_px)
{
    long abs_accum;
    abs_accum = (accum_px >= 0l) ? accum_px : -accum_px;
    if(abs_accum >= 2200l) return 1792l;
    if(abs_accum >= 1700l) return 1536l;
    if(abs_accum >= 1200l) return 1280l;
    if(abs_accum >= 800l)  return 1024l;
    if(abs_accum >= 460l)  return 768l;
    if(abs_accum >= 220l)  return 512l;
    return 256l;
}

static long Browser_InertiaStepPx(long vel_q8)
{
    long step_px;
    long abs_vel_q8;

    step_px = vel_q8 / 256l;
    if(step_px == 0l)
    {
        step_px = (vel_q8 > 0l) ? 1l : -1l;
    }

    abs_vel_q8 = (vel_q8 >= 0l) ? vel_q8 : -vel_q8;
    if(abs_vel_q8 >= 196608l)
    {
        step_px = (step_px * 7l) / 2l;
    }
    else if(abs_vel_q8 >= 163840l)
    {
        step_px = (step_px * 3l);
    }
    else if(abs_vel_q8 >= 131072l)
    {
        step_px = (step_px * 5l) / 2l;
    }
    else if(abs_vel_q8 >= 98304l)
    {
        step_px = (step_px * 9l) / 4l;
    }
    else if(abs_vel_q8 >= 65536l)
    {
        step_px = (step_px * 2l);
    }
    else if(abs_vel_q8 >= 32768l)
    {
        step_px = (step_px * 3l) / 2l;
    }

    if(step_px == 0l)
    {
        step_px = (vel_q8 > 0l) ? 1l : -1l;
    }
    return step_px;
}

static long Browser_InertiaDecayQ8(long vel_q8)
{
    long abs_vel_q8;
    long decay_num;

    abs_vel_q8 = (vel_q8 >= 0l) ? vel_q8 : -vel_q8;
    if(abs_vel_q8 >= 196608l) decay_num = 255l;
    else if(abs_vel_q8 >= 163840l) decay_num = 254l;
    else if(abs_vel_q8 >= 131072l) decay_num = 254l;
    else if(abs_vel_q8 >= 98304l)  decay_num = 254l;
    else if(abs_vel_q8 >= 65536l)  decay_num = 253l;
    else if(abs_vel_q8 >= 32768l)  decay_num = 251l;
    else if(abs_vel_q8 >= 16384l)  decay_num = 249l;
    else if(abs_vel_q8 >= 8192l)   decay_num = 247l;
    else if(abs_vel_q8 >= 3072l)   decay_num = 244l;
    else decay_num = 238l;

    vel_q8 = (vel_q8 * decay_num) / 256l;
    if((vel_q8 < BROWSER_INERTIA_STOP_Q8) && (vel_q8 > -BROWSER_INERTIA_STOP_Q8))
    {
        vel_q8 = 0l;
    }
    return vel_q8;
}

static unsigned int Touch_DefaultFlags(void)
{
    unsigned int flags = 0u;
#if TOUCH_DEF_SWAP_XY
    flags |= TOUCH_CAL_FLAG_SWAP;
#endif
#if TOUCH_DEF_INVERT_X
    flags |= TOUCH_CAL_FLAG_INVX;
#endif
#if TOUCH_DEF_INVERT_Y
    flags |= TOUCH_CAL_FLAG_INVY;
#endif
    return flags;
}

static void Touch_ApplySwap(unsigned int *ax,unsigned int *ay,unsigned int flags)
{
    if((flags & TOUCH_CAL_FLAG_SWAP) != 0u)
    {
        unsigned int t = *ax;
        *ax = *ay;
        *ay = t;
    }
}

static void Touch_SortAscending(unsigned int *vals,unsigned int count)
{
    unsigned int i,j;
    for(i=0u;i<count;i++)
    {
        for(j=i+1u;j<count;j++)
        {
            if(vals[j] < vals[i])
            {
                unsigned int t = vals[i];
                vals[i] = vals[j];
                vals[j] = t;
            }
        }
    }
}

static unsigned int Touch_ClampCoord(long v,unsigned int vmax)
{
    if(v < 0l) return 0u;
    if(v > (long)vmax) return vmax;
    return (unsigned int)v;
}

static unsigned int Touch_MapAxisLinear(unsigned int raw,unsigned int raw_min,unsigned int raw_max,unsigned int out_max)
{
    unsigned long lv;
    if(raw_max <= raw_min) return 0u;
    if(raw <= raw_min) lv = 0ul;
    else if(raw >= raw_max) lv = (unsigned long)out_max;
    else lv = ((unsigned long)(raw - raw_min) * (unsigned long)out_max) / (unsigned long)(raw_max - raw_min);
    if(lv > (unsigned long)out_max) lv = (unsigned long)out_max;
    return (unsigned int)lv;
}

static unsigned int Touch_MapAxisPiecewise(unsigned int raw,const unsigned int *raw_nodes,const unsigned int *scr_nodes,unsigned int count,unsigned int out_max)
{
    long num, den, v;
    unsigned int i;
    if(count < 2u) return 0u;

    if(raw <= raw_nodes[0])
    {
        den = (long)raw_nodes[1] - (long)raw_nodes[0];
        if(den == 0l) return scr_nodes[0];
        num = ((long)raw - (long)raw_nodes[0]) * ((long)scr_nodes[1] - (long)scr_nodes[0]);
        v = (long)scr_nodes[0] + (num / den);
        return Touch_ClampCoord(v, out_max);
    }

    for(i=0u;i<(count-1u);i++)
    {
        if(raw <= raw_nodes[i+1u])
        {
            den = (long)raw_nodes[i+1u] - (long)raw_nodes[i];
            if(den == 0l) return scr_nodes[i];
            num = ((long)raw - (long)raw_nodes[i]) * ((long)scr_nodes[i+1u] - (long)scr_nodes[i]);
            v = (long)scr_nodes[i] + (num / den);
            return Touch_ClampCoord(v, out_max);
        }
    }

    den = (long)raw_nodes[count-1u] - (long)raw_nodes[count-2u];
    if(den == 0l) return scr_nodes[count-1u];
    num = ((long)raw - (long)raw_nodes[count-1u]) * ((long)scr_nodes[count-1u] - (long)scr_nodes[count-2u]);
    v = (long)scr_nodes[count-1u] + (num / den);
    return Touch_ClampCoord(v, out_max);
}

static unsigned int TouchCal_Checksum(const volatile TOUCH_CAL_STORE *cfg)
{
    const unsigned char *ptr = (const unsigned char *)cfg;
    unsigned int sum = 0x41C6A5F3u;
    unsigned int i;
    for(i=0u; i<(unsigned int)(sizeof(TOUCH_CAL_STORE) - sizeof(unsigned int)); i++)
    {
        sum = (sum << 5) ^ (sum >> 27) ^ (unsigned int)ptr[i];
    }
    return sum;
}

static unsigned int TouchCal_KvaToPa(const void *ptr)
{
    return ((unsigned int)(uintptr_t)ptr) & 0x1FFFFFFFu;
}

static void TouchCal_BootFlashWriteEnable(void)
{
    if((NVMADDR >= TOUCH_CAL_FLASH_BOOT_START_PA) && (NVMADDR <= TOUCH_CAL_FLASH_BOOT_END_PA))
    {
        NVMKEY = 0xAA996655u;
        NVMKEY = 0x556699AAu;
        TOUCH_CAL_NVMBPB_REG = 0x8080u;
        asm volatile("nop");
        asm volatile("nop");
    }
}

static unsigned char TouchCal_FlashOp(unsigned int nvmcon)
{
    unsigned int st;
    st = __builtin_disable_interrupts();
    NVMCONCLR = 0x3000u;
    TouchCal_BootFlashWriteEnable();
    NVMCON = nvmcon;
    Delay_us(10);
    NVMKEY = 0xAA996655u;
    NVMKEY = 0x556699AAu;
    NVMCONSET = 0x8000u;
    while((NVMCON & 0x8000u) != 0u) {}
    asm volatile("nop");
    asm volatile("nop");
    asm volatile("nop");
    asm volatile("nop");
    NVMCONCLR = 0x4000u;
    if((st & 0x1u) != 0u) __builtin_enable_interrupts();
    if((NVMCON & 0x3000u) != 0u)
    {
        NVMCONCLR = 0x3000u;
        return 0u;
    }
    return 1u;
}

static unsigned char TouchCal_LoadOne(const volatile TOUCH_CAL_STORE *cfg)
{
    unsigned int chk;
    unsigned int i;

    if(cfg->magic != TOUCH_CAL_MAGIC) return 0u;
    if(cfg->version != TOUCH_CAL_VERSION) return 0u;
    chk = TouchCal_Checksum(cfg);
    if(chk != cfg->checksum) return 0u;
    if(cfg->raw_x_max <= cfg->raw_x_min) return 0u;
    for(i=1u; i<TOUCH_CAL_Y_NODES; i++)
    {
        if(cfg->raw_y_node[i] <= cfg->raw_y_node[i-1u]) return 0u;
    }

    g_touch_cal = *cfg;
    g_touch_cal_valid = 1u;
    return 1u;
}

static unsigned char TouchCal_Load(void)
{
    const volatile TOUCH_CAL_STORE *cfg0u = (const volatile TOUCH_CAL_STORE *)(uintptr_t)TOUCH_CAL_SLOT0_UVADDR;
    const volatile TOUCH_CAL_STORE *cfg1u = (const volatile TOUCH_CAL_STORE *)(uintptr_t)TOUCH_CAL_SLOT1_UVADDR;
    const volatile TOUCH_CAL_STORE *cfg0c = (const volatile TOUCH_CAL_STORE *)(uintptr_t)TOUCH_CAL_SLOT0_VADDR;
    const volatile TOUCH_CAL_STORE *cfg1c = (const volatile TOUCH_CAL_STORE *)(uintptr_t)TOUCH_CAL_SLOT1_VADDR;

    g_touch_cal_valid = 0u;
    if(TouchCal_LoadOne(cfg0u) != 0u) return 1u;
    if(TouchCal_LoadOne(cfg1u) != 0u) return 1u;
    if(TouchCal_LoadOne(cfg0c) != 0u) return 1u;
    if(TouchCal_LoadOne(cfg1c) != 0u) return 1u;
    return 0u;
}

static unsigned char TouchCal_Save(void)
{
    TOUCH_CAL_STORE cfg;
    unsigned int i;
    unsigned int *src;

    cfg = g_touch_cal;
    cfg.magic = TOUCH_CAL_MAGIC;
    cfg.version = TOUCH_CAL_VERSION;
    cfg.checksum = 0u;
    cfg.checksum = TouchCal_Checksum(&cfg);

    for(i=0u; i<(TOUCH_CAL_ROW_SIZE/4u); i++)
    {
        g_touch_cal_rowbuf[i] = 0xFFFFFFFFu;
        g_touch_cal_rowbuf2[i] = 0xFFFFFFFFu;
    }
    src = (unsigned int *)&cfg;
    for(i=0u; i<(unsigned int)((sizeof(cfg)+3u)/4u); i++)
    {
        g_touch_cal_rowbuf[i] = src[i];
        g_touch_cal_rowbuf2[i] = src[i];
    }

    NVMADDR = TouchCal_KvaToPa((const void *)(uintptr_t)TOUCH_CAL_FLASH_PAGE_VADDR);
    if(TouchCal_FlashOp(0x4004u) == 0u) return 0u;

    NVMADDR = TouchCal_KvaToPa((const void *)(uintptr_t)TOUCH_CAL_SLOT0_VADDR);
    NVMSRCADDR = TouchCal_KvaToPa((const void *)g_touch_cal_rowbuf);
    if(TouchCal_FlashOp(0x4003u) == 0u) return 0u;

    NVMADDR = TouchCal_KvaToPa((const void *)(uintptr_t)TOUCH_CAL_SLOT1_VADDR);
    NVMSRCADDR = TouchCal_KvaToPa((const void *)g_touch_cal_rowbuf2);
    if(TouchCal_FlashOp(0x4003u) == 0u) return 0u;

    return TouchCal_Load();
}

static void Touch_MapRaw(unsigned int raw_x,unsigned int raw_y,unsigned int *tx,unsigned int *ty)
{
    unsigned int flags;
    unsigned int ax = raw_x;
    unsigned int ay = raw_y;
    unsigned int lx, ly;

    if(g_touch_cal_valid != 0u)
    {
        flags = g_touch_cal.flags;
        Touch_ApplySwap(&ax, &ay, flags);
        lx = Touch_MapAxisLinear(ax, g_touch_cal.raw_x_min, g_touch_cal.raw_x_max, (unsigned int)(UI_LCD_W - 1u));
        ly = Touch_MapAxisPiecewise(ay, g_touch_cal.raw_y_node, g_touch_cal_scr_y, TOUCH_CAL_Y_NODES, (unsigned int)(UI_LCD_H - 1u));
    }
    else
    {
        flags = Touch_DefaultFlags();
        Touch_ApplySwap(&ax, &ay, flags);
        lx = Touch_MapAxisLinear(ax, TOUCH_DEF_RAW_X_MIN, TOUCH_DEF_RAW_X_MAX, (unsigned int)(UI_LCD_W - 1u));
        ly = Touch_MapAxisLinear(ay, TOUCH_DEF_RAW_Y_MIN, TOUCH_DEF_RAW_Y_MAX, (unsigned int)(UI_LCD_H - 1u));
    }

    if((flags & TOUCH_CAL_FLAG_INVX) != 0u)
    {
        lx = (unsigned int)(UI_LCD_W - 1u) - lx;
    }
    if((flags & TOUCH_CAL_FLAG_INVY) != 0u)
    {
        ly = (unsigned int)(UI_LCD_H - 1u) - ly;
    }

    *tx = lx;
    *ty = ly;
}

static void TouchCal_DrawDot(unsigned int x,unsigned int y,unsigned int color)
{
    UI_FillRect(x-2u,y-2u,5u,5u,color);
    UI_DrawHLine(x-8u,y,17u,color);
    UI_DrawVLine(x,y-8u,17u,color);
}

static void TouchCal_WaitRelease(void)
{
    unsigned int rx, ry;
    unsigned int quiet = 0u;
    while(quiet < 4u)
    {
        if(touch_read_raw_pair(&rx, &ry) == 0u) quiet++;
        else quiet = 0u;
        Delay_ms(25);
    }
}

static unsigned char TouchCal_CaptureAverage(unsigned int *rx,unsigned int *ry)
{
    unsigned int sx[10];
    unsigned int sy[10];
    unsigned int i, got = 0u;
    unsigned int tx, ty;
    unsigned int minx, maxx, miny, maxy;
    unsigned long sumx = 0ul, sumy = 0ul;

    while(got < 10u)
    {
        if(touch_read_raw_pair(&tx, &ty) != 0u)
        {
            sx[got] = tx;
            sy[got] = ty;
            got++;
        }
        Delay_ms(18);
    }

    minx = maxx = sx[0];
    miny = maxy = sy[0];
    for(i=0u; i<10u; i++)
    {
        if(sx[i] < minx) minx = sx[i];
        if(sx[i] > maxx) maxx = sx[i];
        if(sy[i] < miny) miny = sy[i];
        if(sy[i] > maxy) maxy = sy[i];
        sumx += sx[i];
        sumy += sy[i];
    }

    /* Resistive panels wander a bit, especially near the frame. Be more tolerant here. */
    if((maxx - minx) > 320u) return 0u;
    if((maxy - miny) > 320u) return 0u;

    *rx = (unsigned int)(sumx / 10ul);
    *ry = (unsigned int)(sumy / 10ul);
    return 1u;
}

static void TouchCal_DrawScreen(const TOUCH_CAL_POINT *pts,unsigned int current)
{
    unsigned int i;
    UI_FillScreen(Black);
    UI_Text((const unsigned char *)"TOUCH CALIBRATION",76u,10u,1u,Black,White);
    UI_Text((const unsigned char *)"12 EDGE DOTS",112u,30u,1u,Black,White);
    UI_Text((const unsigned char *)"HOLD EACH ONE STEADY",68u,48u,1u,Black,White);
    for(i=0u; i<12u; i++)
    {
        unsigned int col = Dark_Grey;
        if(i < current) col = Green;
        if(i == current) col = White;
        TouchCal_DrawDot(pts[i].sx, pts[i].sy, col);
    }
}

static unsigned char TouchCal_ComputeLinear(TOUCH_CAL_POINT *pts)
{
    unsigned int flags = Touch_DefaultFlags() & TOUCH_CAL_FLAG_SWAP;
    unsigned int row_y[TOUCH_CAL_Y_NODES];
    unsigned long sum_left = 0ul;
    unsigned long sum_right = 0ul;
    unsigned int i;
    unsigned int ax, ay;
    unsigned int left_avg, right_avg;
    unsigned int top_avg, bottom_avg;
    long span;

    for(i=0u; i<TOUCH_CAL_Y_NODES; i++)
    {
        ax = pts[i].rx;
        ay = pts[i].ry;
        Touch_ApplySwap(&ax, &ay, flags);
        row_y[i] = ay;
        sum_left += (unsigned long)ax;

        ax = pts[i + TOUCH_CAL_Y_NODES].rx;
        ay = pts[i + TOUCH_CAL_Y_NODES].ry;
        Touch_ApplySwap(&ax, &ay, flags);
        row_y[i] = (unsigned int)(((unsigned long)row_y[i] + (unsigned long)ay) / 2ul);
        sum_right += (unsigned long)ax;
    }

    left_avg = (unsigned int)(sum_left / (unsigned long)TOUCH_CAL_Y_NODES);
    right_avg = (unsigned int)(sum_right / (unsigned long)TOUCH_CAL_Y_NODES);
    top_avg = row_y[0];
    bottom_avg = row_y[TOUCH_CAL_Y_NODES - 1u];

    if(right_avg < left_avg) flags |= TOUCH_CAL_FLAG_INVX;
    if(bottom_avg < top_avg) flags |= TOUCH_CAL_FLAG_INVY;

    if(right_avg >= left_avg)
    {
        span = (long)right_avg - (long)left_avg;
        g_touch_cal.raw_x_min = (left_avg > (unsigned int)((span * 12l) / 295l)) ? (left_avg - (unsigned int)((span * 12l) / 295l)) : 0u;
        g_touch_cal.raw_x_max = right_avg + (unsigned int)((span * 12l) / 295l);
    }
    else
    {
        span = (long)left_avg - (long)right_avg;
        g_touch_cal.raw_x_min = (right_avg > (unsigned int)((span * 12l) / 295l)) ? (right_avg - (unsigned int)((span * 12l) / 295l)) : 0u;
        g_touch_cal.raw_x_max = left_avg + (unsigned int)((span * 12l) / 295l);
    }
    if(g_touch_cal.raw_x_max > 4095u) g_touch_cal.raw_x_max = 4095u;
    if((g_touch_cal.raw_x_max - g_touch_cal.raw_x_min) < 120u) return 0u;

    Touch_SortAscending(row_y, TOUCH_CAL_Y_NODES);
    if((row_y[TOUCH_CAL_Y_NODES - 1u] - row_y[0]) < 120u) return 0u;

    /* Resistive panels are not perfectly linear. Keep nodes monotonic instead of failing hard. */
    g_touch_cal.raw_y_node[0] = row_y[0];
    for(i=1u; i<TOUCH_CAL_Y_NODES; i++)
    {
        if(row_y[i] <= g_touch_cal.raw_y_node[i-1u])
        {
            row_y[i] = g_touch_cal.raw_y_node[i-1u] + 1u;
        }
        else if((row_y[i] - g_touch_cal.raw_y_node[i-1u]) < 4u)
        {
            row_y[i] = g_touch_cal.raw_y_node[i-1u] + 4u;
        }
        if(row_y[i] > 4095u) row_y[i] = 4095u;
        g_touch_cal.raw_y_node[i] = row_y[i];
    }

    g_touch_cal.magic = TOUCH_CAL_MAGIC;
    g_touch_cal.version = TOUCH_CAL_VERSION;
    g_touch_cal.flags = flags;
    g_touch_cal.reserved = 0u;
    g_touch_cal_valid = 1u;
    return 1u;
}

static unsigned char TouchCal_Run(void)
{
    TOUCH_CAL_POINT pts[12] = {
        {12u, 8u, 0u, 0u},
        {12u, 52u, 0u, 0u},
        {12u, 96u, 0u, 0u},
        {12u, 143u, 0u, 0u},
        {12u, 187u, 0u, 0u},
        {12u, 231u, 0u, 0u},
        {307u, 8u, 0u, 0u},
        {307u, 52u, 0u, 0u},
        {307u, 96u, 0u, 0u},
        {307u, 143u, 0u, 0u},
        {307u, 187u, 0u, 0u},
        {307u, 231u, 0u, 0u}
    };
    unsigned int i;

    TouchCal_WaitRelease();

    for(i=0u; i<12u; )
    {
        TouchCal_DrawScreen(pts, i);
        if(TouchCal_CaptureAverage(&pts[i].rx, &pts[i].ry) != 0u)
        {
            TouchCal_DrawScreen(pts, i+1u);
            TouchCal_WaitRelease();
            Delay_ms(90);
            i++;
        }
        else
        {
            UI_Text((const unsigned char *)"HOLD STEADY",116u,212u,1u,Black,Yellow);
            TouchCal_WaitRelease();
            Delay_ms(100);
        }
    }

    memset(&g_touch_cal, 0, sizeof(g_touch_cal));
    if(TouchCal_ComputeLinear(pts) == 0u)
    {
        g_touch_cal_valid = 0u;
        UI_FillScreen(Black);
        UI_DrawCenteredMessage((const unsigned char *)"CAL FAILED",96u,Black,White);
        UI_DrawCenteredMessage((const unsigned char *)"TRY FIRMER PRESS",120u,Black,White);
        UI_DrawCenteredMessage((const unsigned char *)"AND HOLD DOTS",144u,Black,White);
        Delay_ms(1100);
        return 0u;
    }

    if(TouchCal_Save() == 0u)
    {
        UI_FillScreen(Black);
        UI_DrawCenteredMessage((const unsigned char *)"CAL OK",100u,Black,White);
        UI_DrawCenteredMessage((const unsigned char *)"SAVE FAILED",122u,Black,White);
        Delay_ms(900);
        return 0u;
    }

    UI_FillScreen(Black);
    UI_DrawCenteredMessage((const unsigned char *)"CAL SAVED",100u,Black,White);
    UI_DrawCenteredMessage((const unsigned char *)"12 EDGE POINTS",122u,Black,White);
    UI_DrawCenteredMessage((const unsigned char *)"STARTING BROWSER",144u,Black,White);
    Delay_ms(800);
    return 1u;
}

static unsigned char TouchCal_StartupRequest(void)
{
    unsigned int rx, ry;
    unsigned int i;
    unsigned char stable = 0u;

    if(g_touch_cal_valid == 0u)
    {
        UI_FillScreen(Black);
        UI_DrawCenteredMessage((const unsigned char *)"NO TOUCH CAL DATA",90u,Black,White);
        UI_DrawCenteredMessage((const unsigned char *)"STARTING CALIBRATION",118u,Black,White);
        UI_DrawCenteredMessage((const unsigned char *)"PLEASE WAIT",146u,Black,White);
        Delay_ms(900);
        return 1u;
    }

    UI_FillScreen(Black);
    UI_DrawCenteredMessage((const unsigned char *)"USB BROWSER",78u,Black,White);
    UI_DrawCenteredMessage((const unsigned char *)"TOUCH SCREEN TO",112u,Black,White);
    UI_DrawCenteredMessage((const unsigned char *)"CALIBRATE  (5 SEC)",138u,Black,White);
    UI_DrawCenteredMessage((const unsigned char *)"USING SAVED CAL",170u,Black,White);

    for(i=0u; i<100u; i++)
    {
        if(touch_read_raw_pair(&rx, &ry) != 0u)
        {
            stable++;
            if(stable >= 2u)
            {
                TouchCal_WaitRelease();
                return 1u;
            }
        }
        else
        {
            stable = 0u;
        }
        Delay_ms(50);
    }
    return 0u;
}

static void Trim_Name_To_Frame(char *txtbuff)
{
    unsigned int i;

    for(i=0u;i<49u;i++)
    {
        if(txtbuff[i] == 0)
        {
            break;
        }

        if((unsigned char)txtbuff[i] < 0x20u)
        {
            txtbuff[i] = ' ';
        }
    }

    if(i > 27u)
    {
        txtbuff[24] = '.';
        txtbuff[25] = '.';
        txtbuff[26] = '.';
        txtbuff[27] = 0;
    }
}

static void Browser_Get_Name(unsigned int index,char *txtbuff)
{
    unsigned int i;
    for(i=0u;i<VFS_NAME_LEN;i++)
    {
        txtbuff[i] = 0;
    }
    FS_Get_Entry_Name(index,txtbuff);
    Trim_Name_To_Frame(txtbuff);
}

static void Browser_ResetViewState(void)
{
    x = 1u;
    scroll_pos_px = 0ul;
    browser_top = 1u;
    print = 0u;
    last_file_message = 0u;
    g_browser_chrome_drawn = 0u;
    g_browser_footer_mode = 0xFFu;
}

static void Browser_RefreshDirectoryCurrentFilter(void)
{
    Number_Of_Files_Indirectory = FS_Open_DirectoryById(Address);
    Browser_ResetViewState();
}

static void Browser_RefreshDirectoryOffsetPreserve(unsigned int offset)
{
    unsigned long keep_scroll;
    unsigned int keep_x;

    keep_scroll = scroll_pos_px;
    keep_x = x;
    FS_Browser_SetOffset(offset);
    Number_Of_Files_Indirectory = FS_Open_DirectoryById(Address);
    scroll_pos_px = keep_scroll;
    x = keep_x;
    Browser_Clamp_Scroll();
    print = 0u;
}

static unsigned int Browser_Row_To_GlobalOrdinal(unsigned int row)
{
    if(Browser_Has_Back_Row() != 0u)
    {
        if(row <= 1u) return 0u;
        return row - 1u;
    }
    return row;
}

static unsigned int Browser_GlobalOrdinal_To_LocalEntry(unsigned int ordinal)
{
    unsigned int offset;

    if((ordinal == 0u) || (Number_Of_Files_Indirectory == 0u))
    {
        return 0u;
    }

    offset = FS_Browser_GetOffset();
    if((ordinal <= offset) || (ordinal > (offset + Number_Of_Files_Indirectory)))
    {
        return 0u;
    }

    return ordinal - offset;
}

static unsigned int Browser_ComputeWindowOffsetForOrdinal(unsigned int ordinal)
{
    unsigned int total_match;
    unsigned int max_offset;
    unsigned int offset;

    total_match = FS_Browser_GetMatchCount();
    if((total_match == 0u) || (ordinal <= 1u))
    {
        return 0u;
    }

    if(ordinal > BROWSER_WINDOW_LEAD) offset = ordinal - BROWSER_WINDOW_LEAD - 1u;
    else offset = 0u;

    if(total_match > VFS_MAX_ENTRIES) max_offset = total_match - VFS_MAX_ENTRIES;
    else max_offset = 0u;
    if(offset > max_offset) offset = max_offset;
    return offset;
}

static unsigned char Browser_VisibleRowsLoaded(void)
{
    unsigned int row;
    unsigned int first_row;
    unsigned int last_row;
    unsigned int total_items;

    total_items = Browser_Total_Items();
    if(total_items == 0u)
    {
        return 1u;
    }

    first_row = (unsigned int)(scroll_pos_px / (unsigned long)ROW_H) + 1u;
    last_row = (unsigned int)((scroll_pos_px + (unsigned long)LIST_VIEW_H - 1ul) / (unsigned long)ROW_H) + 1u;
    if(last_row > total_items) last_row = total_items;

    for(row = first_row; row <= last_row; row++)
    {
        if(Browser_Is_Back_Row(row) != 0u)
        {
            continue;
        }
        if(Browser_Row_To_Entry(row) == 0u)
        {
            return 0u;
        }
    }
    return 1u;
}

static void Browser_EnsureWindowForVisibleRange(void)
{
    unsigned int total_match;
    unsigned int first_row;
    unsigned int last_row;
    unsigned int first_ord;
    unsigned int last_ord;
    unsigned int offset;
    unsigned int max_offset;
    unsigned int new_offset;

    total_match = FS_Browser_GetMatchCount();
    if((total_match <= VFS_MAX_ENTRIES) || (Number_Of_Files_Indirectory == 0u))
    {
        return;
    }

    first_row = (unsigned int)(scroll_pos_px / (unsigned long)ROW_H) + 1u;
    last_row = (unsigned int)((scroll_pos_px + (unsigned long)LIST_VIEW_H - 1ul) / (unsigned long)ROW_H) + 1u;
    if(last_row > Browser_Total_Items()) last_row = Browser_Total_Items();

    first_ord = Browser_Row_To_GlobalOrdinal(first_row);
    if((first_ord == 0u) && (last_row > first_row))
    {
        first_ord = Browser_Row_To_GlobalOrdinal(first_row + 1u);
    }
    last_ord = Browser_Row_To_GlobalOrdinal(last_row);

    if((first_ord == 0u) || (last_ord == 0u))
    {
        return;
    }

    offset = FS_Browser_GetOffset();
    if((first_ord > offset) && (last_ord <= (offset + Number_Of_Files_Indirectory)))
    {
        return;
    }

    if(first_ord > BROWSER_WINDOW_LEAD) new_offset = first_ord - BROWSER_WINDOW_LEAD - 1u;
    else new_offset = 0u;

    if(last_ord > (new_offset + VFS_MAX_ENTRIES))
    {
        new_offset = last_ord - VFS_MAX_ENTRIES;
    }

    if(total_match > VFS_MAX_ENTRIES) max_offset = total_match - VFS_MAX_ENTRIES;
    else max_offset = 0u;
    if(new_offset > max_offset) new_offset = max_offset;

    Browser_RefreshDirectoryOffsetPreserve(new_offset);
}

static void Browser_ScrollbarJumpToY(unsigned int ty)
{
    unsigned int total_items;
    unsigned int target_row;
    unsigned int target_ord;
    unsigned int offset;
    unsigned int max_offset;

    total_items = Browser_Total_Items();
    if(total_items == 0u) return;

    if(ty <= LIST_TOP) target_row = 1u;
    else if(ty >= (LIST_TOP + LIST_VIEW_H)) target_row = total_items;
    else target_row = (unsigned int)(((unsigned long)(ty - LIST_TOP) * (unsigned long)total_items) / (unsigned long)LIST_VIEW_H) + 1u;

    if(target_row > total_items) target_row = total_items;
    if(target_row < 1u) target_row = 1u;

    x = target_row;
    target_ord = Browser_Row_To_GlobalOrdinal(target_row);
    if(target_ord != 0u)
    {
        if(target_ord > BROWSER_WINDOW_LEAD) offset = target_ord - BROWSER_WINDOW_LEAD - 1u;
        else offset = 0u;
        if(FS_Browser_GetMatchCount() > VFS_MAX_ENTRIES) max_offset = FS_Browser_GetMatchCount() - VFS_MAX_ENTRIES;
        else max_offset = 0u;
        if(offset > max_offset) offset = max_offset;
        Browser_RefreshDirectoryOffsetPreserve(offset);
    }

    Browser_Ensure_Selection_Visible();
    print = 0u;
}

static void Browser_SetSearchText(const char *txt)
{
    unsigned int i;
    if(txt == 0)
    {
        g_browser_search_text[0] = 0;
        FS_Browser_SetFilterText(g_browser_search_text);
        return;
    }

    for(i = 0u; i < BROWSER_SEARCH_TERM_MAX; i++)
    {
        if(txt[i] == 0)
        {
            break;
        }
        g_browser_search_text[i] = (char)FS_UpperAscii((unsigned char)txt[i]);
    }
    g_browser_search_text[i] = 0;
    FS_Browser_SetFilterText(g_browser_search_text);
}

static void Browser_LoadSearchText(void)
{
    FS_Browser_GetFilterText(g_browser_search_text);
}

static void Browser_ApplySearchTextAndOffset(unsigned int offset)
{
    Browser_SetSearchText(g_browser_search_text);
    FS_Browser_SetOffset(offset);
    Browser_RefreshDirectoryCurrentFilter();
}

static void Browser_ClearSearch(void)
{
    g_browser_search_text[0] = 0;
    FS_Browser_ClearFilter();
    Browser_RefreshDirectoryCurrentFilter();
}

static void Browser_FormatFoundText(char *out)
{
    char a[16];
    char b[16];
    out[0] = 0;
    strcat(out, "F:");
    tostring3((unsigned long)FS_Browser_GetMatchCount(), a);
    strcat(out, a);
    strcat(out, "/");
    tostring3((unsigned long)FS_Browser_GetVisibleCount(), b);
    strcat(out, b);
}

static unsigned char Browser_Has_Back_Row(void)
{
    return (Directory_Depth > 0u) ? 1u : 0u;
}

static unsigned int Browser_Total_Items(void)
{
    unsigned int total;
    total = FS_Browser_GetMatchCount();
    if(Browser_Has_Back_Row() != 0u)
    {
        return total + 1u;
    }
    return total;
}

static unsigned char Browser_Is_Back_Row(unsigned int row)
{
    if((Browser_Has_Back_Row() != 0u) && (row == 1u))
    {
        return 1u;
    }
    return 0u;
}

static unsigned int Browser_Row_To_Entry(unsigned int row)
{
    return Browser_GlobalOrdinal_To_LocalEntry(Browser_Row_To_GlobalOrdinal(row));
}

static unsigned long Browser_Max_Scroll_Px(void)
{
    unsigned long total_h;

    if(Browser_Total_Items() == 0u)
    {
        return 0ul;
    }

    total_h = (unsigned long)Browser_Total_Items() * (unsigned long)ROW_H;
    if(total_h <= (unsigned long)LIST_VIEW_H)
    {
        return 0ul;
    }

    return total_h - (unsigned long)LIST_VIEW_H;
}

static void Browser_Clamp_Scroll(void)
{
    unsigned long max_scroll;

    max_scroll = Browser_Max_Scroll_Px();
    if(scroll_pos_px > max_scroll)
    {
        scroll_pos_px = max_scroll;
    }

    browser_top = (unsigned int)(scroll_pos_px / (unsigned long)ROW_H) + 1u;
}

static void Browser_Ensure_Selection_Visible(void)
{
    unsigned long sel_top;
    unsigned long sel_bottom;

    if(x < 1u)
    {
        x = 1u;
    }
    if(x > Browser_Total_Items())
    {
        x = Browser_Total_Items();
    }
    if(x < 1u)
    {
        scroll_pos_px = 0ul;
        browser_top = 1u;
        return;
    }

    sel_top = ((unsigned long)(x - 1u)) * (unsigned long)ROW_H;
    sel_bottom = sel_top + (unsigned long)ROW_H;

    if(sel_top < scroll_pos_px)
    {
        scroll_pos_px = sel_top;
    }
    else if(sel_bottom > (scroll_pos_px + (unsigned long)LIST_VIEW_H))
    {
        scroll_pos_px = sel_bottom - (unsigned long)LIST_VIEW_H;
    }

    Browser_Clamp_Scroll();
}

static void Browser_Open_Directory(unsigned long long new_address)
{
    Address = new_address;
    Browser_ClearSearch();
}

static void Browser_Back(void)
{
    if(Directory_Depth > 0u)
    {
        Directory_Depth--;
        Browser_Open_Directory(Directory_Stack[Directory_Depth]);
    }
}

static void UI_DrawHeader(void)
{
    char fs_name[20];
    char found[24];

    UI_ClearClip();
    UI_FillRect(0u,0u,UI_LCD_W,HEADER_H,Dark_Blue);
    UI_DrawHLine(0u,HEADER_H-1u,UI_LCD_W,White);

    if(Directory_Depth > 0u)
    {
        UI_Text((const unsigned char *)"BACK",8u,5u,1u,Dark_Blue,White);
    }

    UI_DrawFrame(248u,2u,68u,20u,White);
    UI_Text((const unsigned char *)"SEARCH",256u,6u,1u,Dark_Blue,White);

    FS_ClearString(fs_name,20u);
    FS_Get_Type_Name(fs_name);
    UI_Text((const unsigned char *)fs_name,176u,5u,1u,Dark_Blue,White);

    found[0] = 0;
    Browser_FormatFoundText(found);
    UI_Text((const unsigned char *)found,78u,5u,1u,Dark_Blue,White);
}

static void Browser_DrawScrollbar(void)
{
    unsigned long max_scroll;
    unsigned int thumb_h;
    unsigned int thumb_y;
    unsigned int total_items;
    unsigned int visible_rows;

    UI_ClearClip();
    UI_FillRect(LIST_DRAW_W,LIST_TOP,SCROLLBAR_W,LIST_VIEW_H,Dark_Grey);
    UI_DrawVLine(LIST_DRAW_W,LIST_TOP,LIST_VIEW_H,White);

    total_items = Browser_Total_Items();
    visible_rows = (LIST_VIEW_H / ROW_H) + 1u;
    if(total_items == 0u)
    {
        return;
    }

    if(total_items <= visible_rows)
    {
        thumb_h = LIST_VIEW_H;
        thumb_y = LIST_TOP;
    }
    else
    {
        thumb_h = (unsigned int)(((unsigned long)LIST_VIEW_H * (unsigned long)visible_rows) / (unsigned long)total_items);
        if(thumb_h < 18u) thumb_h = 18u;
        if(thumb_h > LIST_VIEW_H) thumb_h = LIST_VIEW_H;
        max_scroll = Browser_Max_Scroll_Px();
        if((max_scroll == 0ul) || (thumb_h >= LIST_VIEW_H))
        {
            thumb_y = LIST_TOP;
        }
        else
        {
            thumb_y = LIST_TOP + (unsigned int)((scroll_pos_px * (unsigned long)(LIST_VIEW_H - thumb_h)) / max_scroll);
        }
    }

    UI_FillRect(LIST_DRAW_W + 2u,thumb_y + 1u,SCROLLBAR_W - 4u,thumb_h - 2u,Blue);
    UI_DrawFrame(LIST_DRAW_W + 1u,thumb_y,SCROLLBAR_W - 2u,thumb_h,White);
}

static void UI_DrawFooter(const unsigned char *msg)
{
    UI_ClearClip();
    UI_FillRect(0u,UI_LCD_H-FOOTER_H,UI_LCD_W,FOOTER_H,Dark_Grey);
    UI_DrawHLine(0u,UI_LCD_H-FOOTER_H,UI_LCD_W,White);
    if(msg != 0)
    {
        UI_Text(msg,6u,UI_LCD_H-FOOTER_H+2u,1u,Dark_Grey,White);
    }
}

static void UI_DrawRowAtY(int y,unsigned int item_index)
{
    unsigned int entry;
    unsigned int bg;
    unsigned int fg;
    unsigned char type;

    bg = (item_index == x) ? Blue : Black;
    fg = White;

    UI_FillRectI(0,y,(int)LIST_DRAW_W,(int)ROW_H-2,bg);
    UI_DrawHLineI(0,y + (int)ROW_H - 2,(int)LIST_DRAW_W,Dark_Grey);

    if(y < 0)
    {
        return;
    }

    if(Browser_Is_Back_Row(item_index) != 0u)
    {
        Foldericon(6u,(unsigned int)y);
        UI_Text((const unsigned char *)"BACK",42u,(unsigned int)y + 8u,1u,bg,fg);
        return;
    }

    entry = Browser_Row_To_Entry(item_index);
    if(entry == 0u)
    {
        UI_Text((const unsigned char *)"...",42u,(unsigned int)y + 8u,1u,bg,fg);
        return;
    }
    type = FS_Get_Entry_Type(entry);

    if(type == VFS_TYPE_DIR)
    {
        Foldericon(6u,(unsigned int)y);
    }
    else if(type == VFS_TYPE_AVI)
    {
        AVIicon(6u,(unsigned int)y);
    }
    else if(type == VFS_TYPE_JPEG)
    {
        JPEGicon(6u,(unsigned int)y);
    }
    else if(type == VFS_TYPE_BMP)
    {
        BMPicon(6u,(unsigned int)y);
    }
    else if(type == VFS_TYPE_MOD)
    {
        BLACKicon(6u,(unsigned int)y);
    }
    else if(type == VFS_TYPE_WAV)
    {
        WAVicon(6u,(unsigned int)y);
    }
    else if(type == VFS_TYPE_MP3)
    {
        MP3icon(6u,(unsigned int)y);
    }
    else
    {
        BLACKicon(6u,(unsigned int)y);
    }

    Browser_Get_Name(entry,(char *)Filename_Table);
    UI_Text(Filename_Table,42u,(unsigned int)y + 8u,1u,bg,fg);
}

static void Print_Filelist(void)
{
    unsigned int total_items;
    unsigned int item_index;
    unsigned char footer_mode;
    int y;

    UI_ClearClip();
    if(g_browser_chrome_drawn == 0u)
    {
        UI_FillScreen(Black);
        UI_DrawHeader();
        g_browser_chrome_drawn = 1u;
        g_browser_footer_mode = 0xFFu;
    }

    total_items = Browser_Total_Items();
    if(total_items == 0u)
    {
        UI_SetClipRect(0u,LIST_TOP,UI_LCD_W,LIST_VIEW_H);
        UI_FillRect(0u,LIST_TOP,UI_LCD_W,LIST_VIEW_H,Black);
        UI_ClearClip();
        UI_DrawCenteredMessage((const unsigned char *)"EMPTY DIRECTORY",104u,Black,White);
        if(g_browser_footer_mode != 2u)
        {
            UI_DrawFooter((const unsigned char *)"USB touch browser");
            g_browser_footer_mode = 2u;
        }
        return;
    }

    Browser_Clamp_Scroll();
    Browser_EnsureWindowForVisibleRange();
    if(Browser_VisibleRowsLoaded() == 0u)
    {
        unsigned int first_row;
        unsigned int first_ord;

        first_row = (unsigned int)(scroll_pos_px / (unsigned long)ROW_H) + 1u;
        first_ord = Browser_Row_To_GlobalOrdinal(first_row);
        if((first_ord == 0u) && (first_row < total_items))
        {
            first_ord = Browser_Row_To_GlobalOrdinal(first_row + 1u);
        }
        if(first_ord != 0u)
        {
            Browser_RefreshDirectoryOffsetPreserve(Browser_ComputeWindowOffsetForOrdinal(first_ord));
        }
    }

    UI_SetClipRect(0u,LIST_TOP,LIST_DRAW_W,LIST_VIEW_H);

    item_index = (unsigned int)(scroll_pos_px / (unsigned long)ROW_H) + 1u;
    y = (int)LIST_TOP - (int)(scroll_pos_px % (unsigned long)ROW_H);

    while((y < (int)(LIST_TOP + LIST_VIEW_H)) && (item_index <= total_items))
    {
        UI_DrawRowAtY(y,item_index);
        y += (int)ROW_H;
        item_index++;
    }

    if(y < (int)(LIST_TOP + LIST_VIEW_H))
    {
        UI_FillRectI(0,y,(int)LIST_DRAW_W,(int)(LIST_TOP + LIST_VIEW_H) - y,Black);
    }

    UI_ClearClip();
    Browser_DrawScrollbar();

    footer_mode = (last_file_message != 0u) ? 1u : 0u;
    if(g_browser_footer_mode != footer_mode)
    {
        if(footer_mode != 0u)
        {
            UI_DrawFooter((const unsigned char *)"Tap again to open/play");
        }
        else if(g_browser_search_text[0] != 0)
        {
            UI_DrawFooter((const unsigned char *)"Swipe, right bar, or SEARCH");
        }
        else
        {
            UI_DrawFooter((const unsigned char *)"Swipe or use right bar, tap to open");
        }
        g_browser_footer_mode = footer_mode;
    }
}

static unsigned int Touch_Row_From_Y(unsigned int y)
{
    unsigned long pos;
    unsigned int row;

    if(y < LIST_TOP) return 0u;
    if(y >= (LIST_TOP + LIST_VIEW_H)) return 0u;

    pos = scroll_pos_px + (unsigned long)(y - LIST_TOP);
    row = (unsigned int)(pos / (unsigned long)ROW_H) + 1u;
    if(row > Browser_Total_Items()) return 0u;
    return row;
}

/* ===== BMP/JPEG image open path ===== */

static unsigned char BMP_Read_Byte(unsigned long pos,unsigned char *value)
{
    return FS_Read_CurrentFile_Byte(pos,value);
}

static unsigned int BMP_Read_LE16(unsigned long pos)
{
    unsigned char b0;
    unsigned char b1;
    if(BMP_Read_Byte(pos+0ul,&b0)==0u) return 0u;
    if(BMP_Read_Byte(pos+1ul,&b1)==0u) return 0u;
    return (unsigned int)b0 | ((unsigned int)b1 << 8);
}

static unsigned long BMP_Read_LE32(unsigned long pos)
{
    unsigned char b0,b1,b2,b3;
    if(BMP_Read_Byte(pos+0ul,&b0)==0u) return 0ul;
    if(BMP_Read_Byte(pos+1ul,&b1)==0u) return 0ul;
    if(BMP_Read_Byte(pos+2ul,&b2)==0u) return 0ul;
    if(BMP_Read_Byte(pos+3ul,&b3)==0u) return 0ul;
    return (unsigned long)b0 |
           ((unsigned long)b1 << 8) |
           ((unsigned long)b2 << 16) |
           ((unsigned long)b3 << 24);
}

static unsigned char BMP_Mask_To_8(unsigned long value,unsigned long mask)
{
    unsigned long max_value;

    if(mask == 0ul) return 0u;

    value &= mask;
    while((mask & 1ul) == 0ul)
    {
        mask >>= 1;
        value >>= 1;
    }

    max_value = mask;
    if(max_value == 0ul) return 0u;

    return (unsigned char)((value*255ul + (max_value/2ul))/max_value);
}

static unsigned int BMP_Pack_RGB565(unsigned char r,unsigned char g,unsigned char b)
{
    return ((unsigned int)(r & 0xF8u) << 8) | ((unsigned int)(g & 0xFCu) << 3) | ((unsigned int)b >> 3);
}

static unsigned char BMP_Display_CurrentFile(void)
{
    unsigned long file_size;
    unsigned long off_bits;
    unsigned long dib_size;
    long src_w_signed;
    long src_h_signed;
    unsigned long src_w;
    unsigned long src_h;
    unsigned int planes;
    unsigned int bpp;
    unsigned long compression;
    unsigned long clr_used;
    unsigned long stride;
    unsigned long palette_colors;
    unsigned int palette565[256];
    unsigned long red_mask;
    unsigned long green_mask;
    unsigned long blue_mask;
    unsigned char top_down;
    unsigned long target_w;
    unsigned long target_h;
    unsigned int off_x;
    unsigned int off_y;
    unsigned long dy;
    unsigned long dx;
    unsigned long src_x;
    unsigned long src_y;
    unsigned long src_row;
    unsigned long row_pos;
    unsigned long pixel_pos;
    unsigned long raw;
    unsigned char b0,b1,b2,b3;
    unsigned char pr,pg,pb;
    unsigned int color;
    unsigned long i;

    file_size = FS_Get_CurrentFile_Size();
    if(file_size < 54ul) return 0u;

    if((BMP_Read_Byte(0ul,&b0)==0u)||(BMP_Read_Byte(1ul,&b1)==0u)) return 0u;
    if((b0!='B')||(b1!='M')) return 0u;

    off_bits = BMP_Read_LE32(10ul);
    dib_size = BMP_Read_LE32(14ul);
    src_w_signed = (long)BMP_Read_LE32(18ul);
    src_h_signed = (long)BMP_Read_LE32(22ul);
    planes = BMP_Read_LE16(26ul);
    bpp = BMP_Read_LE16(28ul);
    compression = BMP_Read_LE32(30ul);
    clr_used = BMP_Read_LE32(46ul);

    if((planes!=1u)||(src_w_signed<=0l)||(src_h_signed==0l)) return 0u;

    top_down = 0u;
    if(src_h_signed<0l)
    {
        top_down=1u;
        src_h=(unsigned long)(0l-src_h_signed);
    }
    else
    {
        src_h=(unsigned long)src_h_signed;
    }
    src_w=(unsigned long)src_w_signed;

    if((bpp!=8u)&&(bpp!=16u)&&(bpp!=24u)&&(bpp!=32u)) return 0u;
    if((compression!=0ul)&&(compression!=3ul)) return 0u;

    stride=((src_w * (unsigned long)bpp + 31ul) / 32ul) * 4ul;

    if(((bpp==16u)||(bpp==32u))&&(compression==3ul)&&(off_bits>=66ul))
    {
        red_mask=BMP_Read_LE32(54ul);
        green_mask=BMP_Read_LE32(58ul);
        blue_mask=BMP_Read_LE32(62ul);
    }
    else if(bpp==16u)
    {
        red_mask=0xF800ul;
        green_mask=0x07E0ul;
        blue_mask=0x001Ful;
    }
    else if(bpp==32u)
    {
        red_mask=0x00FF0000ul;
        green_mask=0x0000FF00ul;
        blue_mask=0x000000FFul;
    }
    else
    {
        red_mask=0ul;
        green_mask=0ul;
        blue_mask=0ul;
    }

    if(bpp==8u)
    {
        if(clr_used==0ul) palette_colors=256ul;
        else palette_colors=clr_used;
        if(palette_colors>256ul) palette_colors=256ul;

        for(i=0ul;i<palette_colors;i++)
        {
            if(BMP_Read_Byte(54ul + i*4ul + 0ul,&pb)==0u) return 0u;
            if(BMP_Read_Byte(54ul + i*4ul + 1ul,&pg)==0u) return 0u;
            if(BMP_Read_Byte(54ul + i*4ul + 2ul,&pr)==0u) return 0u;
            palette565[i]=BMP_Pack_RGB565(pr,pg,pb);
        }
        for(;i<256ul;i++)
        {
            palette565[i]=0u;
        }
    }

    target_w=src_w;
    target_h=src_h;
    if((target_w>320ul)||(target_h>240ul))
    {
        if((320ul*target_h) <= (240ul*target_w))
        {
            target_w=320ul;
            target_h=(src_h * 320ul) / src_w;
            if(target_h==0ul) target_h=1ul;
        }
        else
        {
            target_h=240ul;
            target_w=(src_w * 240ul) / src_h;
            if(target_w==0ul) target_w=1ul;
        }
    }

    off_x=(unsigned int)((320ul-target_w)/2ul);
    off_y=(unsigned int)((240ul-target_h)/2ul);

    for(dy=0ul;dy<target_h;dy++)
    {
        src_y=(dy * src_h) / target_h;
        if(top_down==0u) src_row=(src_h-1ul)-src_y;
        else src_row=src_y;
        row_pos=off_bits + (src_row * stride);

        for(dx=0ul;dx<target_w;dx++)
        {
            src_x=(dx * src_w) / target_w;

            if(bpp==24u)
            {
                pixel_pos=row_pos + src_x*3ul;
                if(BMP_Read_Byte(pixel_pos+0ul,&pb)==0u) return 0u;
                if(BMP_Read_Byte(pixel_pos+1ul,&pg)==0u) return 0u;
                if(BMP_Read_Byte(pixel_pos+2ul,&pr)==0u) return 0u;
                color=BMP_Pack_RGB565(pr,pg,pb);
            }
            else if(bpp==32u)
            {
                pixel_pos=row_pos + src_x*4ul;
                raw=BMP_Read_LE32(pixel_pos);
                pr=BMP_Mask_To_8(raw,red_mask);
                pg=BMP_Mask_To_8(raw,green_mask);
                pb=BMP_Mask_To_8(raw,blue_mask);
                color=BMP_Pack_RGB565(pr,pg,pb);
            }
            else if(bpp==16u)
            {
                pixel_pos=row_pos + src_x*2ul;
                raw=(unsigned long)BMP_Read_LE16(pixel_pos);
                pr=BMP_Mask_To_8(raw,red_mask);
                pg=BMP_Mask_To_8(raw,green_mask);
                pb=BMP_Mask_To_8(raw,blue_mask);
                color=BMP_Pack_RGB565(pr,pg,pb);
            }
            else
            {
                pixel_pos=row_pos + src_x;
                if(BMP_Read_Byte(pixel_pos,&b0)==0u) return 0u;
                color=palette565[b0];
            }

            UI_DrawPixel(off_x+(unsigned int)dx,off_y+(unsigned int)dy,color);
        }
    }

    (void)dib_size;
    return 1u;
}

static unsigned char Browser_Row_Is_Image(unsigned int row)
{
    unsigned int entry;
    unsigned char type;

    entry = Browser_Row_To_Entry(row);
    if(entry == 0u) return 0u;

    type = FS_Get_Entry_Type(entry);
    if((type == VFS_TYPE_JPEG) || (type == VFS_TYPE_BMP))
    {
        return 1u;
    }

    return 0u;
}

static unsigned int Browser_Find_Image_Row(unsigned int current_row,int direction)
{
    int row;
    int total;

    total = (int)Browser_Total_Items();
    row = (int)current_row;

    while(1)
    {
        row += direction;
        if((row < 1) || (row > total))
        {
            break;
        }

        if(Browser_Row_Is_Image((unsigned int)row) != 0u)
        {
            return (unsigned int)row;
        }
    }

    return current_row;
}

static unsigned char Browser_Display_Image_Row(unsigned int row)
{
    unsigned int entry;
    unsigned char type;
    unsigned char ok;

    entry = Browser_Row_To_Entry(row);
    if(entry == 0u) return 0u;

    type = FS_Get_Entry_Type(entry);
    if((type != VFS_TYPE_JPEG) && (type != VFS_TYPE_BMP)) return 0u;

    if(FS_Open_File_By_Index(entry) == 0u) return 0u;

    UI_FillScreen(Black);

    if(type == VFS_TYPE_JPEG) ok = JPEG_Display_CurrentFile();
    else ok = BMP_Display_CurrentFile();

    UI_DrawFooter((const unsigned char *)"Swipe L/R next-prev, tap exit");
    if(ok == 0u)
    {
        UI_FillScreen(Black);
        UI_DrawCenteredMessage((const unsigned char *)"IMAGE ERROR",110u,Black,White);
        UI_DrawFooter((const unsigned char *)"Tap to return");
    }

    return 1u;
}

static void Browser_View_Image(unsigned int start_row)
{
    unsigned int tx = 0u;
    unsigned int ty = 0u;
    unsigned int start_x = 0u;
    unsigned int start_y = 0u;
    unsigned int last_x = 0u;
    unsigned int last_y = 0u;
    unsigned char touch_down = 0u;
    unsigned int next_row;
    int dx;
    int dy;

    x = start_row;
    if(Browser_Display_Image_Row(x) == 0u)
    {
        return;
    }

    while(1)
    {
        USBH_Service();

        if(Touch_ReadPoint(&tx,&ty) != 0u)
        {
            if(touch_down == 0u)
            {
                touch_down = 1u;
                start_x = tx;
                start_y = ty;
                last_x = tx;
                last_y = ty;
            }
            else
            {
                last_x = tx;
                last_y = ty;
            }
        }
        else if(touch_down != 0u)
        {
            dx = (int)last_x - (int)start_x;
            dy = (int)last_y - (int)start_y;

            if((dx > (int)SWIPE_IMAGE_TH) && (abs_i(dx) > abs_i(dy)))
            {
                next_row = Browser_Find_Image_Row(x,-1);
                if(next_row != x)
                {
                    x = next_row;
                    Browser_Display_Image_Row(x);
                }
            }
            else if((dx < -(int)SWIPE_IMAGE_TH) && (abs_i(dx) > abs_i(dy)))
            {
                next_row = Browser_Find_Image_Row(x,1);
                if(next_row != x)
                {
                    x = next_row;
                    Browser_Display_Image_Row(x);
                }
            }
            else
            {
                print = 0u;
                g_browser_chrome_drawn = 0u;
                g_browser_footer_mode = 0xFFu;
                Browser_Ensure_Selection_Visible();
                return;
            }

            touch_down = 0u;
            Delay_ms(100);
        }
    }
}

static void Browser_SearchDrawButton(unsigned int x0,unsigned int y0,unsigned int w,unsigned int h,const unsigned char *label,unsigned char active)
{
    unsigned int bg;
    bg = (active != 0u) ? Blue : Dark_Grey;
    UI_FillRect(x0,y0,w,h,bg);
    UI_DrawFrame(x0,y0,w,h,White);
    UI_Text(label,x0 + 6u,y0 + 7u,1u,bg,White);
}

static void Browser_SearchDrawScreen(void)
{
    unsigned int row;
    unsigned int col;
    unsigned int idx;
    unsigned int sx;
    unsigned int sy;
    char stats[40];
    char n1[16];
    char n2[16];
    char n3[16];
    unsigned char keybuf[2];
    static const unsigned char keymap[] = "1234567890ABCDEFGHIJKLMNOPQRSTUVWXYZ";

    UI_FillScreen(Black);
    UI_FillRect(0u,0u,UI_LCD_W,22u,Dark_Blue);
    UI_DrawHLine(0u,22u,UI_LCD_W,White);
    UI_Text((const unsigned char *)"FOLDER SEARCH",8u,4u,1u,Dark_Blue,White);

    UI_Text((const unsigned char *)"FIND:",8u,30u,1u,Black,White);
    UI_FillRect(56u,28u,256u,18u,Black);
    if(g_browser_search_text[0] != 0)
    {
        UI_Text((const unsigned char *)g_browser_search_text,56u,30u,1u,Black,White);
    }
    else
    {
        UI_Text((const unsigned char *)"<ALL FILES>",56u,30u,1u,Black,White);
    }

    stats[0] = 0;
    strcat(stats, "FOUND ");
    tostring3((unsigned long)FS_Browser_GetMatchCount(), n1);
    strcat(stats, n1);
    strcat(stats, " / ");
    tostring3((unsigned long)FS_Browser_GetVisibleCount(), n2);
    strcat(stats, n2);
    strcat(stats, "  PAGE ");
    tostring3((unsigned long)(FS_Browser_GetOffset() + 1u), n3);
    strcat(stats, n3);
    UI_Text((const unsigned char *)stats,8u,50u,1u,Black,White);

    Browser_SearchDrawButton(2u,72u,50u,24u,(const unsigned char *)"OPEN",0u);
    Browser_SearchDrawButton(55u,72u,50u,24u,(const unsigned char *)"BKSP",0u);
    Browser_SearchDrawButton(108u,72u,50u,24u,(const unsigned char *)"CLR",0u);
    Browser_SearchDrawButton(161u,72u,50u,24u,(const unsigned char *)"ALL",0u);
    Browser_SearchDrawButton(214u,72u,50u,24u,(const unsigned char *)"PG-",0u);
    Browser_SearchDrawButton(267u,72u,50u,24u,(const unsigned char *)"PG+",0u);

    idx = 0u;
    for(row = 0u; row < 4u; row++)
    {
        for(col = 0u; col < 9u; col++)
        {
            sx = 2u + (col * 35u);
            sy = 104u + (row * 28u);
            keybuf[0] = keymap[idx++];
            keybuf[1] = 0u;
            Browser_SearchDrawButton(sx,sy,33u,24u,keybuf,0u);
        }
    }

    UI_DrawFooter((const unsigned char *)"Type search, page, then OPEN");
}

static unsigned int Browser_SearchHit(unsigned int tx,unsigned int ty)
{
    unsigned int row;
    unsigned int col;
    unsigned int sx;
    unsigned int sy;
    static const unsigned char keymap[] = "1234567890ABCDEFGHIJKLMNOPQRSTUVWXYZ";

    if((ty >= 72u) && (ty < 96u))
    {
        if((tx >= 2u) && (tx < 52u)) return 100u;
        if((tx >= 55u) && (tx < 105u)) return 101u;
        if((tx >= 108u) && (tx < 158u)) return 102u;
        if((tx >= 161u) && (tx < 211u)) return 103u;
        if((tx >= 214u) && (tx < 264u)) return 104u;
        if((tx >= 267u) && (tx < 317u)) return 105u;
    }

    for(row = 0u; row < 4u; row++)
    {
        for(col = 0u; col < 9u; col++)
        {
            sx = 2u + (col * 35u);
            sy = 104u + (row * 28u);
            if((tx >= sx) && (tx < (sx + 33u)) && (ty >= sy) && (ty < (sy + 24u)))
            {
                return (unsigned int)keymap[(row * 9u) + col];
            }
        }
    }

    return 0u;
}

static void Browser_SearchRescan(unsigned int offset)
{
    UI_FillRect(0u,50u,UI_LCD_W,16u,Black);
    UI_Text((const unsigned char *)"SCANNING...",8u,50u,1u,Black,White);
    Browser_ApplySearchTextAndOffset(offset);
    if((FS_Browser_GetOffset() != 0u) && (FS_Browser_GetOffset() >= FS_Browser_GetMatchCount()))
    {
        Browser_ApplySearchTextAndOffset(0u);
    }
}

static void Browser_SearchScreen(void)
{
    unsigned int tx;
    unsigned int ty;
    unsigned int start_x;
    unsigned int start_y;
    unsigned char touch_down;
    unsigned char moved;
    unsigned int hit;
    unsigned int len;

    Browser_LoadSearchText();
    Browser_SearchDrawScreen();
    touch_down = 0u;
    moved = 0u;
    start_x = 0u;
    start_y = 0u;

    while(1)
    {
        USBH_Service();
        if(Touch_ReadPoint(&tx,&ty) != 0u)
        {
            if(touch_down == 0u)
            {
                touch_down = 1u;
                moved = 0u;
                start_x = tx;
                start_y = ty;
            }
            else if((absdiff_u(tx,start_x) > TAP_MOVE_TH) || (absdiff_u(ty,start_y) > TAP_MOVE_TH))
            {
                moved = 1u;
            }
        }
        else if(touch_down != 0u)
        {
            touch_down = 0u;
            if(moved == 0u)
            {
                hit = Browser_SearchHit(start_x,start_y);
                if(hit == 100u)
                {
                    return;
                }
                else if(hit == 101u)
                {
                    len = 0u;
                    while((len < BROWSER_SEARCH_TERM_MAX) && (g_browser_search_text[len] != 0)) len++;
                    if(len > 0u)
                    {
                        g_browser_search_text[len - 1u] = 0;
                        Browser_SearchRescan(0u);
                        Browser_SearchDrawScreen();
                    }
                }
                else if((hit == 102u) || (hit == 103u))
                {
                    g_browser_search_text[0] = 0;
                    Browser_SearchRescan(0u);
                    Browser_SearchDrawScreen();
                }
                else if(hit == 104u)
                {
                    if(FS_Browser_GetOffset() >= VFS_MAX_ENTRIES)
                    {
                        Browser_SearchRescan(FS_Browser_GetOffset() - VFS_MAX_ENTRIES);
                        Browser_SearchDrawScreen();
                    }
                }
                else if(hit == 105u)
                {
                    if((FS_Browser_GetOffset() + Number_Of_Files_Indirectory) < FS_Browser_GetMatchCount())
                    {
                        Browser_SearchRescan(FS_Browser_GetOffset() + VFS_MAX_ENTRIES);
                        Browser_SearchDrawScreen();
                    }
                }
                else if((hit >= (unsigned int)'0') && (hit <= (unsigned int)'Z'))
                {
                    len = 0u;
                    while((len < BROWSER_SEARCH_TERM_MAX) && (g_browser_search_text[len] != 0)) len++;
                    if(len < BROWSER_SEARCH_TERM_MAX)
                    {
                        g_browser_search_text[len] = (char)hit;
                        g_browser_search_text[len + 1u] = 0;
                        Browser_SearchRescan(0u);
                        Browser_SearchDrawScreen();
                    }
                }
            }
            Delay_ms(10);
        }
    }
}

static void Browser_ShowFileNotice(unsigned int entry)
{
    unsigned char type;
    type = FS_Get_Entry_Type(entry);
    last_file_message = 1u;

    if(type == VFS_TYPE_AVI)
    {
        UI_DrawFooter((const unsigned char *)"AVI open not enabled");
    }
    else if(type == VFS_TYPE_JPEG)
    {
        UI_DrawFooter((const unsigned char *)"Tap again to open JPEG");
    }
    else if(type == VFS_TYPE_BMP)
    {
        UI_DrawFooter((const unsigned char *)"Tap again to open BMP");
    }
    else if(type == VFS_TYPE_MOD)
    {
        UI_DrawFooter((const unsigned char *)"Tap again to play module");
    }
    else if(type == VFS_TYPE_WAV)
    {
        UI_DrawFooter((const unsigned char *)"Tap again to play WAV");
    }
    else if(type == VFS_TYPE_MP3)
    {
        UI_DrawFooter((const unsigned char *)"Tap again to play MP3");
    }
    else
    {
        UI_DrawFooter((const unsigned char *)"File type not opened here");
    }
}

static void Browser_Open_Selected(void)
{
    unsigned long long selected_address;
    unsigned int entry;
    unsigned char type;

    if((Browser_Total_Items() == 0u) || (x < 1u))
    {
        return;
    }

    if(Browser_Is_Back_Row(x) != 0u)
    {
        Browser_Back();
        return;
    }

    entry = Browser_Row_To_Entry(x);
    if(entry == 0u) return;

    type = FS_Get_Entry_Type(entry);
    if(type == VFS_TYPE_DIR)
    {
        selected_address = FS_Get_Entry_Id(entry);
        if(Directory_Depth < 15u)
        {
            Directory_Stack[Directory_Depth] = Address;
            Directory_Depth++;
        }
        Browser_Open_Directory(selected_address);
        return;
    }

    if((type == VFS_TYPE_JPEG) || (type == VFS_TYPE_BMP))
    {
        Browser_View_Image(x);
        return;
    }

    if(type == VFS_TYPE_MOD)
    {
        MOD_PlayerScreen(entry);
        print = 0u;
        last_file_message = 0u;
        g_browser_chrome_drawn = 0u;
        g_browser_footer_mode = 0xFFu;
        return;
    }

    if((type == VFS_TYPE_WAV) || (type == VFS_TYPE_MP3))
    {
        AFP_PlayerScreen(entry);
        print = 0u;
        last_file_message = 0u;
        g_browser_chrome_drawn = 0u;
        g_browser_footer_mode = 0xFFu;
        return;
    }

    Browser_ShowFileNotice(entry);
}

static void Handle_Tap(unsigned int tx,unsigned int ty)
{
    unsigned int row;

    if(ty < HEADER_H)
    {
        if((tx < 70u) && (Directory_Depth > 0u))
        {
            Browser_Back();
            return;
        }
        if(tx >= 248u)
        {
            Browser_SearchScreen();
            return;
        }
    }

    if((ty >= LIST_TOP) && (ty < (LIST_TOP + LIST_VIEW_H)) && (tx >= LIST_DRAW_W))
    {
        Browser_ScrollbarJumpToY(ty);
        return;
    }

    row = Touch_Row_From_Y(ty);
    if(row == 0u)
    {
        return;
    }

    if(row != x)
    {
        x = row;
        last_file_message = 0u;
        Browser_Ensure_Selection_Visible();
        print = 0u;
        return;
    }

    Browser_Open_Selected();
}

static unsigned char Touch_ReadPoint(unsigned int *tx,unsigned int *ty)
{
    unsigned int raw_x;
    unsigned int raw_y;

    if(touch_read_raw_pair(&raw_x, &raw_y) == 0u)
    {
        return 0u;
    }

    Touch_MapRaw(raw_x, raw_y, tx, ty);
    return 1u;
}

int main(void)
{
    unsigned int tx = 0u;
    unsigned int ty = 0u;
    unsigned int touch_start_x = 0u;
    unsigned int touch_start_y = 0u;
    unsigned int touch_last_y = 0u;
    unsigned int touch_drag_travel_px = 0u;
    long touch_dir_accum_px = 0l;
    unsigned char touch_down = 0u;
    unsigned char touch_moved = 0u;
    long delta_y_q8 = 0l;
    long scroll_velocity_q8 = 0l;
    long touch_seed_velocity_q8 = 0l;
    long touch_throw_q8 = 0l;

    InitPorts();
    Init_Spi();

    INTCONbits.MVEC = 1u;
    __builtin_enable_interrupts();

    TRISE = 0xFFFF;
    TRISEbits.TRISE4 = 1;
    TRISEbits.TRISE8 = 1;
    TRISEbits.TRISE9 = 1;
    TRISGbits.TRISG15 = 1;
    LATGbits.LATG15 = 0;
    LATEbits.LATE4 = 0;
    LATEbits.LATE8 = 0;
    LATEbits.LATE9 = 0;

    TFT_init();
    UI_FillScreen(Black);
    UI_DrawCenteredMessage((const unsigned char *)"USB BROWSER",90u,Black,White);
    UI_DrawCenteredMessage((const unsigned char *)"INIT",118u,Black,White);

    init_ADC();
    Delay_ms(50);
    TouchCal_Load();
    if(TouchCal_StartupRequest() != 0u)
    {
        TouchCal_Run();
    }
    else
    {
        UI_FillScreen(Black);
        UI_DrawCenteredMessage((const unsigned char *)"SAVED CAL LOADED",104u,Black,White);
        UI_DrawCenteredMessage((const unsigned char *)"STARTING BROWSER",132u,Black,White);
        Delay_ms(450);
    }

    SDcard_init();
    if(USBH_IsReady() == 0u)
    {
        UI_FillScreen(Black);
        UI_DrawCenteredMessage((const unsigned char *)"USB INIT FAIL",118u,Black,White);
        while(1)
        {
            USBH_Service();
        }
    }

    UI_FillScreen(Black);
    UI_DrawCenteredMessage((const unsigned char *)"READ FILESYSTEM",118u,Black,White);
    if(Init_FileSystem() == 0u)
    {
        UI_FillScreen(Black);
        UI_DrawCenteredMessage((const unsigned char *)"FS INIT FAIL",118u,Black,White);
        while(1)
        {
            USBH_Service();
        }
    }

    Directory_Depth = 0u;
    Address = FS_Get_RootId();
    Browser_ClearSearch();

    while(1)
    {
        USBH_Service();
        if(USBH_IsReady() == 0u)
        {
            UI_FillScreen(Black);
            UI_DrawCenteredMessage((const unsigned char *)"USB DISCONNECTED",140u,Black,White);
            while(1)
            {
                USBH_Service();
            }
        }

        if((touch_down == 0u) && (scroll_velocity_q8 != 0l))
        {
            long step_px;
            unsigned long max_scroll;

            step_px = Browser_InertiaStepPx(scroll_velocity_q8);

            if(step_px > 0l)
            {
                scroll_pos_px += (unsigned long)step_px;
            }
            else
            {
                unsigned long neg;
                neg = (unsigned long)(-step_px);
                if(neg > scroll_pos_px) scroll_pos_px = 0ul;
                else scroll_pos_px -= neg;
            }

            Browser_Clamp_Scroll();
            max_scroll = Browser_Max_Scroll_Px();
            if((scroll_pos_px == 0ul) || (scroll_pos_px >= max_scroll))
            {
                scroll_velocity_q8 = 0l;
            }
            else
            {
                scroll_velocity_q8 = Browser_InertiaDecayQ8(scroll_velocity_q8);
            }
            print = 0u;
        }

        Browser_Clamp_Scroll();

        if(print == 0u)
        {
            Print_Filelist();
            print = 1u;
        }

        if(Touch_ReadPoint(&tx,&ty) != 0u)
        {
            if(touch_down == 0u)
            {
                g_browser_skip_release_tap = (scroll_velocity_q8 != 0l) ? 1u : 0u;
                touch_seed_velocity_q8 = scroll_velocity_q8;
                touch_throw_q8 = 0l;
                touch_drag_travel_px = 0u;
                touch_dir_accum_px = 0l;
                scroll_velocity_q8 = 0l;
                touch_down = 1u;
                touch_moved = 0u;
                touch_start_x = tx;
                touch_start_y = ty;
                touch_last_y = ty;
            }
            else
            {
                long raw_dy;
                unsigned int abs_dy;
                long drag_step_px;
                long drag_gain_q8;

                if((touch_start_x >= LIST_DRAW_W) && (ty >= LIST_TOP) && (ty < (LIST_TOP + LIST_VIEW_H)))
                {
                    touch_moved = 1u;
                    Browser_ScrollbarJumpToY(ty);
                    touch_last_y = ty;
                }
                else
                {
                    raw_dy = (long)touch_last_y - (long)ty;
                    abs_dy = (unsigned int)((raw_dy >= 0l) ? raw_dy : -raw_dy);
                    touch_last_y = ty;

                    if((absdiff_u(tx,touch_start_x) > TAP_MOVE_TH) || (absdiff_u(ty,touch_start_y) > TAP_MOVE_TH))
                    {
                        touch_moved = 1u;
                    }

                    if(touch_moved != 0u)
                    {
                        touch_drag_travel_px += abs_dy;
                        if((touch_dir_accum_px != 0l) && (Browser_SameDirection(touch_dir_accum_px, raw_dy) == 0u))
                        {
                            touch_dir_accum_px = 0l;
                        }
                        touch_dir_accum_px += raw_dy;
                        drag_gain_q8 = (Browser_DragGainQ8(abs_dy) * Browser_LongSwipeBoostQ8(touch_drag_travel_px)) / 256l;
                        drag_gain_q8 = (drag_gain_q8 * Browser_ContinuousSwipeBoostQ8(touch_dir_accum_px)) / 256l;
                        drag_step_px = (raw_dy * drag_gain_q8) / 256l;
                        if((drag_step_px == 0l) && (raw_dy != 0l))
                        {
                            drag_step_px = (raw_dy > 0l) ? 1l : -1l;
                        }

                        if(drag_step_px > 0l)
                        {
                            scroll_pos_px += (unsigned long)drag_step_px;
                        }
                        else if(drag_step_px < 0l)
                        {
                            unsigned long neg = (unsigned long)(-drag_step_px);
                            if(neg > scroll_pos_px) scroll_pos_px = 0ul;
                            else scroll_pos_px -= neg;
                        }

                        touch_throw_q8 = Browser_ClampThrowQ8(touch_throw_q8 + (raw_dy * 256l));
                        delta_y_q8 = raw_dy * Browser_FlingGainQ8(abs_dy);
                        if((touch_seed_velocity_q8 != 0l) && (Browser_SameDirection(touch_seed_velocity_q8, delta_y_q8) != 0u))
                        {
                            scroll_velocity_q8 = Browser_ClampVelocityQ8((touch_seed_velocity_q8 + scroll_velocity_q8 + delta_y_q8) / 2l);
                        }
                        else
                        {
                            scroll_velocity_q8 = Browser_ClampVelocityQ8(((scroll_velocity_q8 * 2l) + delta_y_q8) / 3l);
                        }
                        Browser_Clamp_Scroll();
                        last_file_message = 0u;
                        print = 0u;
                    }
                }
            }
        }
        else if(touch_down != 0u)
        {
            if((touch_start_x >= LIST_DRAW_W) && (touch_start_y >= LIST_TOP) && (touch_start_y < (LIST_TOP + LIST_VIEW_H)))
            {
                scroll_velocity_q8 = 0l;
            }
            else if((g_browser_skip_release_tap == 0u) && (touch_moved == 0u))
            {
                Handle_Tap(touch_start_x,touch_start_y);
            }
            else if(touch_moved != 0u)
            {
                long release_q8;

                release_q8 = scroll_velocity_q8 + ((touch_throw_q8 * 3l) / 4l) + (touch_dir_accum_px * 64l);
                if((touch_seed_velocity_q8 != 0l) && (Browser_SameDirection(touch_seed_velocity_q8, release_q8) != 0u))
                {
                    release_q8 += (touch_seed_velocity_q8 / 3l);
                }
                scroll_velocity_q8 = Browser_ClampVelocityQ8(release_q8);
                if((scroll_velocity_q8 < BROWSER_INERTIA_MIN_Q8) && (scroll_velocity_q8 > -BROWSER_INERTIA_MIN_Q8))
                {
                    scroll_velocity_q8 = 0l;
                }
            }
            else
            {
                scroll_velocity_q8 = 0l;
            }

            touch_seed_velocity_q8 = 0l;
            touch_throw_q8 = 0l;
            touch_drag_travel_px = 0u;
            touch_dir_accum_px = 0l;
            g_browser_skip_release_tap = 0u;
            touch_down = 0u;
            Delay_ms(2);
        }
    }
}
