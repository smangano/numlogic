/* The same test as e3.c for any scanner code, with a plain letter-by-letter pass instead of the bit tricks that are
   special to 1494 (my own code).  A column is the list of states entering the first unread bit at ticks 0..n-1.
   For each column v and each t < 8 the program computes S_v(t) = F^n(x + 2^n t) and counts how many different answer
   tuples there are through 0, 1, 2 and 3 extra bits.  Every tie through two or three bits between different columns
   is verified exactly and printed with the first high input (below 4096) on which the two columns split.
   usage: gcc -O2 -fopenmp -o eg eg.c && ./eg CODE NMAX [FULL]     (widths up to 64; rows up to 126 bits)            */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned __int128 u128;
typedef struct { uint64_t b, c, x; } col;
typedef struct { uint64_t h0, h1; uint32_t id; } sig;
static int ROW[3][2];
static inline int feed(col *v, int n, int bit){                 /* pass one bit through the n scanners; returns the bit left behind */
    uint64_t nb = 0, nc = 0; int c = bit;
    for (int i = 0; i < n; i++){ int s = (int)((v->b >> i) & 1) | ((int)((v->c >> i) & 1) << 1), r = ROW[s][c], q = r >> 1; c = r & 1;
        nb |= (uint64_t)(q & 1) << i; nc |= (uint64_t)(q >> 1) << i; }
    v->b = nb; v->c = nc; return c; }
static u128 S(col v, int n, unsigned t){ u128 r = 0; int p = 0;
    while (t || v.b || v.c){ int e = feed(&v, n, t & 1); t >>= 1; r |= (u128)e << p; p++; if (p > 126){ fprintf(stderr, "row too wide\n"); exit(1); } }
    return r; }
static inline uint64_t mix(uint64_t h, uint64_t x){ h ^= x + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2); h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 31; return h; }
static int cmpcol(const void *p, const void *q){ const col *a = p, *b = q; if (a->b != b->b) return a->b < b->b ? -1 : 1; if (a->c != b->c) return a->c < b->c ? -1 : 1; return 0; }
static int cmpcolx(const void *p, const void *q){ int r = cmpcol(p, q); if (r) return r; const col *a = p, *b = q; return a->x < b->x ? -1 : a->x > b->x; }
static int cmpsig(const void *p, const void *q){ const sig *a = p, *b = q; if (a->h0 != b->h0) return a->h0 < b->h0 ? -1 : 1; if (a->h1 != b->h1) return a->h1 < b->h1 ? -1 : 1; return 0; }
static void show(col v, int n){ for (int i = 0; i < n; i++) putchar((v.b >> i) & 1 ? 'B' : (v.c >> i) & 1 ? 'C' : 'A'); }
int main(int argc, char **argv){
    long CODE = atol(argv[1]); int NMAX = atoi(argv[2]), FULL = argc > 3 ? atoi(argv[3]) : NMAX;
    for (int q = 0; q < 3; q++) for (int b = 0; b < 2; b++){ long r = CODE; for (int i = 0; i < 2 * q + b; i++) r /= 6; ROW[q][b] = (int)(r % 6); }
    if (ROW[0][0] != 0){ fprintf(stderr, "state A must copy a zero and stay\n"); return 1; }
    long cnt = 1; col *W = malloc(sizeof(col)); W[0].b = W[0].c = 0; W[0].x = 0;
    for (int n = 0; n <= NMAX; n++){
        if (n){                                                  /* grow: both bits through the n-1 scanners, then the new start state */
            col *X = malloc(2 * cnt * sizeof(col));
            #pragma omp parallel for schedule(static)
            for (long i = 0; i < cnt; i++) for (int bit = 0; bit < 2; bit++){ col v = W[i]; int e = feed(&v, n - 1, bit); { int q = ROW[0][e] >> 1; if (q & 1) v.b |= 1ULL << (n - 1); if (q >> 1) v.c |= 1ULL << (n - 1); } v.x = W[i].x | ((uint64_t)bit << (n - 1)); X[2 * i + bit] = v; }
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
