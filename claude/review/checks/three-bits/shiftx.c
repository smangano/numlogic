/* Adversarial probe for the three-bit question on 1494 (my own code; words, not complete columns).
   Middle blocks u = CB A^m and v = A^m CB behind a common beginning X.  A common ending cancels (Codex's cancel_suffix),
   so X u and X v tie through k bits exactly when the rows they leave agree on the high inputs 0 .. 2^k - 1.
   X runs over all words of length <= LX that obey the gap rule and have at most K marks (B or C).
   Printed per shift m: how many X tie through two bits and through three bits, how many of those also obey the gap
   rule across the junction on both sides, and the first examples.
   usage: gcc -O2 -o shiftx shiftx.c && ./shiftx LX K m [m ...]        (LX + m + 2 <= 64)                              */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef struct { uint64_t b, c; } col;
static inline uint64_t pre(uint64_t x){ x ^= x << 1; x ^= x << 2; x ^= x << 4; x ^= x << 8; x ^= x << 16; x ^= x << 32; return x; }
static inline int feed(col *v, int n, int bit){
    uint64_t mask = n == 64 ? ~0ULL : ((1ULL << n) - 1), non = v->b | v->c, inc = pre(non), c = ((inc << 1) ^ (bit ? ~0ULL : 0)) & mask;
    int out = bit ^ (n ? (int)((inc >> (n - 1)) & 1) : 0);
    uint64_t nb = ~non & c & mask, nc = v->b & ~c;
    v->b = nb; v->c = nc; return out; }
static u128 S(col v, int n, unsigned t){ u128 r = 0; int p = 0;
    while (t || v.b || v.c){ int e = feed(&v, n, t & 1); t >>= 1; r |= (u128)e << p; p++; if (p > 126){ fprintf(stderr, "row too wide\n"); exit(1); } }
    return r; }
static int LX, K, m; static long n2, n3, g2, g3, total; static int shown2, shown3;
static void show(col v, int n){ for (int i = 0; i < n; i++) putchar((v.b >> i) & 1 ? 'B' : (v.c >> i) & 1 ? 'C' : 'A'); }
static void test(col x, int len, int last){                      /* last = position of the last mark of X, or -1 */
    col u = x, v = x; int n = len + m + 2;
    u.c |= 1ULL << len; u.b |= 1ULL << (len + 1);                /* X C B A^m */
    v.c |= 1ULL << (len + m); v.b |= 1ULL << (len + m + 1);      /* X A^m C B */
    total++;
    int k = 0; for (unsigned t = 0; t < 8; t++){ if (S(u, n, t) != S(v, n, t)) break; k = t + 1; }
    if (k < 4) return;
    int rule = last < 0 || ((len - last) % 3 == 2 && (len + m - last) % 3 == 2);
    n2++; g2 += rule;
    if (k == 8){ n3++; g3 += rule; }
    if ((k == 8 && shown3 < 6) || (k < 8 && rule && shown2 < 3)){ (k == 8 ? shown3++ : shown2++);
        printf("   m %2d  ties through %d bits%s:  X = ", m, k == 8 ? 3 : 2, rule ? ", gap rule holds at the junction" : ""); show(x, len); printf("  (%d letters)\n", len); } }
static void rec(col x, int len, int pos, int last, int marks){   /* choose the letters of X from position pos on */
    if (pos == len){ test(x, len, last); return; }
    rec(x, len, pos + 1, last, marks);
    if (marks == K) return;
    if (last < 0){ col y = x; y.b |= 1ULL << pos; rec(y, len, pos + 1, pos, marks + 1); y = x; y.c |= 1ULL << pos; rec(y, len, pos + 1, pos, marks + 1); }
    else { int g = (pos - last) % 3; if (!g) return; col y = x; if (g == 1) y.b |= 1ULL << pos; else y.c |= 1ULL << pos; rec(y, len, pos + 1, pos, marks + 1); } }
int main(int argc, char **argv){
    LX = atoi(argv[1]); K = atoi(argv[2]);
    for (int a = 3; a < argc; a++){ m = atoi(argv[a]); n2 = n3 = g2 = g3 = total = 0; shown2 = shown3 = 0;
        if (LX + m + 2 > 64){ printf("m %d: too long\n", m); continue; }
        for (int len = 0; len <= LX; len++){ col x = {0, 0}; rec(x, len, 0, -1, 0); }
        printf("m %2d (m mod 3 = %d): %ld beginnings tried | tie through two bits: %ld (gap rule at the junction: %ld) | through three bits: %ld (gap rule: %ld)\n", m, m % 3, total, n2, g2, n3, g3); fflush(stdout); }
    return 0; }
