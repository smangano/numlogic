/* Copy-flip tables 1494, 14031, 18015: the merged search of merged.py in C, for widths beyond 40 bits.

       gcc -O2 -fopenmp -o /tmp/merged claude/review/checks/merged-search/merged.c
       /tmp/merged N [CODE]            CODE is 1494 (default), 14031 or 18015; N at most 56

   Same method and same output columns as merged.py (see its header): for each n the classes of the inputs of exactly
   n bits (inputs with the same column word), the largest excursion H above the starting width before the width first
   drops below n or a cycle closes, and the number of inputs and of classes by excursion height.  Two more columns
   describe the first n ticks alone: the widest row at tick n, and the largest gain over n at any tick below n.

   A word is packed two bits per letter (A, B, C = 0, 1, 2), tick 0 in the lowest bits.  Level n holds the words of all
   strings of n bits, with the number of strings in each, in an open-addressing table.  Memory: 24 bytes per slot, about
   7 GB at N = 50.  The table for one level is kept while the next is built. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>

typedef unsigned __int128 u128;
typedef struct { uint64_t lo, hi, cnt; } Ent;               /* cnt == 0 marks an empty slot */
typedef struct { Ent *e; uint64_t cap, size; } Tab;

static const int NEXT[3][2] = {{0, 1}, {2, 0}, {0, 0}};     /* NEXT[state][bit] */
static const int OUT[3][2] = {{0, 1}, {1, 0}, {1, 0}};      /* OUT[state][bit] */
static int Q0 = 0;
static uint16_t SCAN[3][256];       /* row scan, 8 cells: output byte | next state << 8 */
static uint16_t DUAL[2][256];       /* column step, 4 letters: output byte | next bit << 8 */

static void tables(void) {
    for (int q = 0; q < 3; q++)
        for (int byte = 0; byte < 256; byte++) {
            int s = q, o = 0;
            for (int i = 0; i < 8; i++) { int b = (byte >> i) & 1; o |= OUT[s][b] << i; s = NEXT[s][b]; }
            SCAN[q][byte] = (uint16_t)(o | s << 8);
        }
    for (int b0 = 0; b0 < 2; b0++)
        for (int byte = 0; byte < 256; byte++) {
            int b = b0, o = 0;
            for (int i = 0; i < 4; i++) {
                int q = (byte >> (2 * i)) & 3;
                if (q == 3) q = 0;                           /* never occurs */
                o |= NEXT[q][b] << (2 * i); b = OUT[q][b];
            }
            DUAL[b0][byte] = (uint16_t)(o | b << 8);
        }
}

static inline int width(u128 x) {
    uint64_t hi = (uint64_t)(x >> 64), lo = (uint64_t)x;
    return hi ? 128 - __builtin_clzll(hi) : lo ? 64 - __builtin_clzll(lo) : 0;
}

static inline u128 tick(u128 x) {                           /* one tick; x must be below 2^118 */
    u128 y = 0; int q = Q0, sh = 0;
    while (x || q) {
        unsigned e = SCAN[q][(unsigned)(x & 255)];
        y |= (u128)(e & 255) << sh; q = (int)(e >> 8); x >>= 8; sh += 8;
    }
    return y >> 1;
}

/* the word of the next column: D_b(u) followed by the start state; u has letters 0..n */
static inline u128 step(u128 u, int n, int b) {
    u128 v = 0;
    for (int sh = 0; sh < 2 * (n + 1); sh += 8) {
        unsigned e = DUAL[b][(unsigned)(u >> sh) & 255];
        v |= (u128)(e & 255) << sh; b = (int)(e >> 8);
    }
    v &= (((u128)1) << (2 * (n + 1))) - 1;
    return v | (u128)Q0 << (2 * (n + 1));
}

static inline uint64_t hash(uint64_t lo, uint64_t hi) {
    uint64_t h = (lo ^ (hi * 0x9E3779B97F4A7C15ull)) * 0xBF58476D1CE4E5B9ull;
    h ^= h >> 31; h *= 0x94D049BB133111EBull; h ^= h >> 29;
    return h;
}

static Tab make(uint64_t want) {
    Tab t; t.cap = 1024; t.size = 0;
    while (t.cap < want) t.cap <<= 1;
    t.e = calloc(t.cap, sizeof(Ent));
    if (!t.e) { fprintf(stderr, "out of memory at %llu slots\n", (unsigned long long)t.cap); exit(1); }
    return t;
}

static void insert(Tab *t, u128 key, uint64_t cnt);

static void grow(Tab *t) {
    Tab big = make(t->cap * 2);
    for (uint64_t i = 0; i < t->cap; i++)
        if (t->e[i].cnt) insert(&big, (u128)t->e[i].hi << 64 | t->e[i].lo, t->e[i].cnt);
    free(t->e); *t = big;
}

static void insert(Tab *t, u128 key, uint64_t cnt) {
    uint64_t lo = (uint64_t)key, hi = (uint64_t)(key >> 64), mask = t->cap - 1, i = hash(lo, hi) & mask;
    while (t->e[i].cnt) {
        if (t->e[i].lo == lo && t->e[i].hi == hi) { t->e[i].cnt += cnt; return; }
        i = (i + 1) & mask;
    }
    t->e[i].lo = lo; t->e[i].hi = hi; t->e[i].cnt = cnt;
    if (++t->size * 10 > t->cap * 8) grow(t);
}

typedef struct { int best, ticks, wide, gain, overflow; } Fate;

/* From the word of an n-bit input: the row at tick n and the widths before it, then the row is followed until its
   width first drops below n or it closes a cycle. */
static Fate fate(u128 u, int n) {
    uint8_t w[64]; int top[64];
    Fate f = {n, 0, 0, 0, 0};
    for (int t = 0; t < n; t++) { w[t] = (uint8_t)((u >> (2 * t)) & 3); top[t] = n - 1; }
    u128 z = 0; int s = n;
    for (;;) {
        int any = 0, b = 0;
        for (int t = 0; t < n; t++) any |= w[t];
        if (!any) break;
        for (int t = 0; t < n; t++) {
            if (b) top[t] = s;
            int q = w[t]; w[t] = (uint8_t)NEXT[q][b]; b = OUT[q][b];
        }
        if (b) z |= (u128)1 << (s - n);
        s++;
    }
    f.wide = width(z);
    for (int t = 0; t < n; t++) { int g = top[t] - t + 1 - n; if (g > f.gain) f.gain = g; }
    for (int t = 1; t < n; t++) {
        int wd = top[t] - t + 1;
        if (wd < n) { f.ticks = t; return f; }
        if (wd > f.best) f.best = wd;
    }
    int t = n; u128 saved = z; long power = 1, lam = 0;
    for (;;) {
        int wd = width(z);
        if (wd < n) break;
        if (wd > f.best) f.best = wd;
        if (wd > 116) { f.overflow = 1; break; }
        z = tick(z); t++;
        if (z == saved) break;
        if (++lam == power) { saved = z; power *= 2; lam = 0; }
    }
    f.ticks = t;
    return f;
}

int main(int argc, char **argv) {
    int N = argc > 1 ? atoi(argv[1]) : 30, code = argc > 2 ? atoi(argv[2]) : 1494;
    Q0 = code == 1494 ? 0 : code == 14031 ? 1 : 2;
    if (N > 56) { fprintf(stderr, "N at most 56\n"); return 1; }
    tables();
    double t0 = omp_get_wtime();
    Tab S = make(1024);
    insert(&S, (u128)Q0, 1);                                /* the word of the empty string: the start state */
    for (int n = 1; n <= N; n++) {
        Tab T = make(S.size * 5 / 2);
        for (uint64_t i = 0; i < S.cap; i++)
            if (S.e[i].cnt) insert(&T, step((u128)S.e[i].hi << 64 | S.e[i].lo, n - 1, 1), S.e[i].cnt);
        uint64_t counts[128], kinds[128]; memset(counts, 0, sizeof counts); memset(kinds, 0, sizeof kinds);
        int H = 0, longest = 0, wide = 0, gain = 0, overflow = 0;
        #pragma omp parallel
        {
            uint64_t c[128], k2[128]; memset(c, 0, sizeof c); memset(k2, 0, sizeof k2);
            int h = 0, lg = 0, wd = 0, gn = 0, ov = 0;
            #pragma omp for schedule(dynamic, 8192) nowait
            for (uint64_t i = 0; i < T.cap; i++)
                if (T.e[i].cnt) {
                    Fate f = fate((u128)T.e[i].hi << 64 | T.e[i].lo, n);
                    c[f.best - n] += T.e[i].cnt; k2[f.best - n]++;
                    if (f.best - n > h) h = f.best - n;
                    if (f.ticks > lg) lg = f.ticks;
                    if (f.wide > wd) wd = f.wide;
                    if (f.gain > gn) gn = f.gain;
                    ov |= f.overflow;
                }
            #pragma omp critical
            {
                for (int k = 0; k < 128; k++) { counts[k] += c[k]; kinds[k] += k2[k]; }
                if (h > H) H = h;
                if (lg > longest) longest = lg;
                if (wd > wide) wide = wd;
                if (gn > gain) gain = gn;
                overflow |= ov;
            }
        }
        uint64_t total = 0;
        for (int k = 0; k < 128; k++) total += counts[k];
        if (total != (uint64_t)1 << (n - 1) || overflow) {
            printf("FAILED at n=%d: total %llu, overflow %d\n", n, (unsigned long long)total, overflow);
            return 1;
        }
        printf("%d n=%2d  H=%2d  classes=%9llu of %llu inputs  counts by height:", code, n, H,
               (unsigned long long)T.size, (unsigned long long)1 << (n - 1));
        for (int k = 0; k <= H; k++) printf(" %llu", (unsigned long long)counts[k]);
        printf("   classes by height:");
        for (int k = 0; k <= H; k++) printf(" %llu", (unsigned long long)kinds[k]);
        printf("   widest at tick n: n%+d  largest gain below tick n: %d  longest run: %d  [%.0f s]\n",
               wide - n, gain, longest, omp_get_wtime() - t0);
        fflush(stdout);
        if (n < N)
            for (uint64_t i = 0; i < S.cap; i++)
                if (S.e[i].cnt) insert(&T, step((u128)S.e[i].hi << 64 | S.e[i].lo, n - 1, 0), S.e[i].cnt);
        free(S.e); S = T;
    }
    return 0;
}
