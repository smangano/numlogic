/* Do the rows after n ticks on high inputs 0..7 determine the column of scanner states on 1494?   (my own code)
   A column is the list of states entering the first unread bit at ticks 0..n-1 (Lean: start 1494 x n), kept as two bit
   masks (B, C) over ticks.  Columns of all padded n-bit inputs are grown width by width with both bits and deduplicated.
   For each column v and each t < 8 the program computes S_v(t) = F^n(x + 2^n t) by passing t and then zeros through the
   n scanners, and counts how many different answer tuples there are through 0, 1, 2 and 3 extra bits.
   usage: gcc -O2 -fopenmp -o e3 e3.c && ./e3 NMAX [FULL]     FULL = last width at which the four counts are printed (default 32); later widths only
                               compare the count through three bits with the number of columns and list any tie.      */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned __int128 u128;
typedef struct { uint64_t b, c, x; } col;
typedef struct { uint64_t h0, h1; uint32_t id; } sig;
static inline uint64_t pre(uint64_t x){ x ^= x << 1; x ^= x << 2; x ^= x << 4; x ^= x << 8; x ^= x << 16; x ^= x << 32; return x; }
static inline int feed(col *v, int n, int bit){                 /* pass one bit through the n scanners; returns the bit left behind */
    uint64_t mask = n == 64 ? ~0ULL : ((1ULL << n) - 1), non = v->b | v->c, inc = pre(non), c = ((inc << 1) ^ (bit ? ~0ULL : 0)) & mask;
    int out = bit ^ (n ? (int)((inc >> (n - 1)) & 1) : 0);
    uint64_t nb = ~non & c & mask, nc = v->b & ~c;
    v->b = nb; v->c = nc; return out; }
static u128 S(col v, int n, unsigned t){ u128 r = 0; int p = 0;
    while (t || v.b || v.c){ int e = feed(&v, n, t & 1); t >>= 1; r |= (u128)e << p; p++; if (p > 126){ fprintf(stderr, "row too wide\n"); exit(1); } }
    return r; }
static inline uint64_t mix(uint64_t h, uint64_t x){ h ^= x + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2); h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 31; return h; }
static int cmpcol(const void *p, const void *q){ const col *a = p, *b = q; if (a->b != b->b) return a->b < b->b ? -1 : 1; if (a->c != b->c) return a->c < b->c ? -1 : 1; return 0; }
static int cmpcolx(const void *p, const void *q){ int r = cmpcol(p, q); if (r) return r; const col *a = p, *b = q; return a->x < b->x ? -1 : a->x > b->x; }
static int cmpsig(const void *p, const void *q){ const sig *a = p, *b = q; if (a->h0 != b->h0) return a->h0 < b->h0 ? -1 : 1; if (a->h1 != b->h1) return a->h1 < b->h1 ? -1 : 1; return 0; }
static void show(col v, int n){ for (int i = 0; i < n; i++) putchar((v.b >> i) & 1 ? 'B' : (v.c >> i) & 1 ? 'C' : 'A'); }
int main(int argc, char **argv){
    int NMAX = atoi(argv[1]), FULL = argc > 2 ? atoi(argv[2]) : 32;
    long cnt = 1; col *W = malloc(sizeof(col)); W[0].b = W[0].c = 0; W[0].x = 0;
    for (int n = 0; n <= NMAX; n++){
        if (n){                                                  /* grow: both bits through the n-1 scanners, then the new start state */
            col *X = malloc(2 * cnt * sizeof(col));
            #pragma omp parallel for schedule(static)
            for (long i = 0; i < cnt; i++) for (int bit = 0; bit < 2; bit++){ col v = W[i]; int e = feed(&v, n - 1, bit); if (e) v.b |= 1ULL << (n - 1); v.x = W[i].x | ((uint64_t)bit << (n - 1)); X[2 * i + bit] = v; }
            qsort(X, 2 * cnt, sizeof(col), cmpcolx); long m = 0;
            for (long i = 0; i < 2 * cnt; i++) if (!m || cmpcol(&X[i], &X[m - 1])) X[m++] = X[i];
            free(W); W = realloc(X, m * sizeof(col)); cnt = m; }
        long distinct[4] = {0, 0, 0, 0};
        int klo = n <= FULL ? 0 : 2;
        for (int k = 3; k >= klo; k--){
            sig *G = malloc(cnt * sizeof(sig));
            #pragma omp parallel for schedule(dynamic, 4096)
            for (long i = 0; i < cnt; i++){ uint64_t h0 = 1, h1 = 2;
                for (unsigned t = 0; t < (1u << k); t++){ u128 r = S(W[i], n, t); h0 = mix(h0, (uint64_t)r); h0 = mix(h0, (uint64_t)(r >> 64)); h1 = mix(h1 ^ 0xABCDEF, (uint64_t)(r >> 64) + 77); h1 = mix(h1, (uint64_t)r ^ 0x5555); }
                G[i].h0 = h0; G[i].h1 = h1; G[i].id = (uint32_t)i; }
            qsort(G, cnt, sizeof(sig), cmpsig); long d = 0;
            for (long i = 0; i < cnt; i++){ if (!i || cmpsig(&G[i], &G[i - 1])) d++;
                else if (k >= 2){                                 /* a tie: verify exactly and print it */
                    col u = W[G[i - 1].id], v = W[G[i].id]; int same = 1; for (unsigned t = 0; t < (1u << k); t++) if (S(u, n, t) != S(v, n, t)) same = 0;
                    unsigned split = 0; for (unsigned t = 0; t < 4096 && !split; t++) if (S(u, n, t) != S(v, n, t)) split = t;
                    printf("   width %d tie through %d bits%s: ", n, k, same ? "" : " (hash only!)"); show(u, n); printf(" | "); show(v, n); printf("  first split at high input %u  inputs %llu %llu\n", split, (unsigned long long)u.x, (unsigned long long)v.x); } }
            distinct[k] = d; free(G); }
        if (n <= FULL) printf("width %2d  columns %9ld  distinct answers through 0,1,2,3 bits: %ld %ld %ld %ld\n", n, cnt, distinct[0], distinct[1], distinct[2], distinct[3]);
        else printf("width %2d  columns %9ld  distinct answers through 3 bits: %ld%s\n", n, cnt, distinct[3], distinct[3] == cnt ? "" : "   <-- THREE BITS FAIL");
        fflush(stdout); }
    return 0; }
