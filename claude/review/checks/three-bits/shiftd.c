/* For the pair CB A^m / A^m CB on 1494: which residue classes modulo 8 and 16 contain an input y < 2^BITS on which the
   two words leave the same row?  (my own probe; the C form of shifts.py)      usage: ./shiftd BITS m [m ...]           */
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
static u128 S(col v, int n, uint64_t t){ u128 r = 0; int p = 0;
    while (t || v.b || v.c){ int e = feed(&v, n, (int)(t & 1)); t >>= 1; r |= (u128)e << p; p++; if (p > 126) exit(1); }
    return r; }
int main(int argc, char **argv){ int B = atoi(argv[1]);
    for (int a = 2; a < argc; a++){ int m = atoi(argv[a]), n = m + 2; col u = {2, 1}, v = {1ULL << (m + 1), 1ULL << m};
        long first8[8]; for (int i = 0; i < 8; i++) first8[i] = -1; int seen16[16] = {0}; long agree = 0;
        for (uint64_t y = 0; y < (1ULL << B); y++) if (S(u, n, y) == S(v, n, y)){ agree++; if (first8[y & 7] < 0) first8[y & 7] = (long)y; seen16[y & 15] = 1; }
        int c8 = 0, c16 = 0; for (int i = 0; i < 8; i++) c8 += first8[i] >= 0; for (int i = 0; i < 16; i++) c16 += seen16[i];
        printf("m %2d (mod 3: %d)  agreeing inputs below 2^%d: %ld  classes modulo 8: %d  modulo 16: %d  smallest per class modulo 8:", m, m % 3, B, agree, c8, c16);
        for (int i = 0; i < 8; i++) printf(" %ld", first8[i]); printf("\n"); fflush(stdout); }
    return 0; }
