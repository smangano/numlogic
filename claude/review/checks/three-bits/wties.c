/* Three-bit test on windows instead of complete columns, for 1494 (my own code).
   A window of length r is the first r letters of a complete column of some width >= r (letters = scanner states by tick).
   The windows of length r are the closure of { start(a, r-1) ++ [A] : a < 2^(r-1) } under passing one more bit.
   A common ending cancels (Codex's cancel_suffix): two complete columns of any width that agree after position r tie
   through k bits exactly when their first r letters do.  So if no two windows of length r tie through three bits, then
   every miss of the three-bit test, at every width, has its last disagreement after position r.
   The program counts the windows and the different answer tuples through 2 and 3 bits and prints every verified tie.
   usage: gcc -O2 -fopenmp -o wties wties.c && ./wties R [TABLE_BITS]      (R <= 62; default table 2^27 entries)        */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
typedef unsigned __int128 u128;
typedef struct { uint64_t b, c; } col;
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
static int cmpsig(const void *p, const void *q){ const sig *a = p, *b = q; if (a->h0 != b->h0) return a->h0 < b->h0 ? -1 : 1; if (a->h1 != b->h1) return a->h1 < b->h1 ? -1 : 1; return 0; }
static void show(col v, int n){ for (int i = 0; i < n; i++) putchar((v.b >> i) & 1 ? 'B' : (v.c >> i) & 1 ? 'C' : 'A'); }
static col *tab; static uint64_t tmask; static long count;
#define FREE(e) ((e).b == ~0ULL)
static int insert(col k){ uint64_t i = mix(mix(7, k.b), k.c) & tmask;
    while (!FREE(tab[i])){ if (tab[i].b == k.b && tab[i].c == k.c) return 0; i = (i + 1) & tmask; }
    tab[i] = k; count++; return 1; }
int main(int argc, char **argv){
    int R = atoi(argv[1]), bits = argc > 2 ? atoi(argv[2]) : 27;
    long cnt = 1; col *W = malloc(sizeof(col)); W[0].b = W[0].c = 0;
    for (int n = 1; n <= R - 1; n++){                            /* complete columns of width R - 1, as in e3.c */
        col *X = malloc(2 * cnt * sizeof(col));
        #pragma omp parallel for schedule(static)
        for (long i = 0; i < cnt; i++) for (int bit = 0; bit < 2; bit++){ col v = W[i]; int e = feed(&v, n - 1, bit); if (e) v.b |= 1ULL << (n - 1); X[2 * i + bit] = v; }
        qsort(X, 2 * cnt, sizeof(col), cmpcol); long m = 0;
        for (long i = 0; i < 2 * cnt; i++) if (!m || cmpcol(&X[i], &X[m - 1])) X[m++] = X[i];
        free(W); W = realloc(X, m * sizeof(col)); cnt = m; }
    uint64_t cap = 1ULL << bits; tmask = cap - 1; tab = malloc(cap * sizeof(col)); memset(tab, 0xff, cap * sizeof(col));
    col *stack = malloc((cap / 2) * sizeof(col)); long top = 0;
    for (long i = 0; i < cnt; i++) if (insert(W[i])) stack[top++] = W[i];      /* the appended A adds nothing to the masks */
    while (top){ col w = stack[--top]; for (int bit = 0; bit < 2; bit++){ col v = w; feed(&v, R, bit);
        if (insert(v)){ if (count > (long)(cap / 2) - 2){ printf("table full\n"); return 1; } stack[top++] = v; } } }
    free(stack); free(W);
    col *V = malloc(count * sizeof(col)); long m = 0; for (uint64_t i = 0; i < cap; i++) if (!FREE(tab[i])) V[m++] = tab[i];
    free(tab);
    printf("length %d  complete columns of width %d: %ld  windows: %ld\n", R, R - 1, cnt, m); fflush(stdout);
    for (int k = 3; k >= 2; k--){
        sig *G = malloc(m * sizeof(sig));
        #pragma omp parallel for schedule(dynamic, 4096)
        for (long i = 0; i < m; i++){ uint64_t h0 = 1, h1 = 2;
            for (unsigned t = 0; t < (1u << k); t++){ u128 r = S(V[i], R, t); h0 = mix(h0, (uint64_t)r); h0 = mix(h0, (uint64_t)(r >> 64)); h1 = mix(h1 ^ 0xABCDEF, (uint64_t)(r >> 64) + 77); h1 = mix(h1, (uint64_t)r ^ 0x5555); }
            G[i].h0 = h0; G[i].h1 = h1; G[i].id = (uint32_t)i; }
        qsort(G, m, sizeof(sig), cmpsig); long d = 0, ties = 0;
        for (long i = 0; i < m; i++){ if (!i || cmpsig(&G[i], &G[i - 1])) d++;
            else { col u = V[G[i - 1].id], v = V[G[i].id]; int same = 1; for (unsigned t = 0; t < (1u << k); t++) if (S(u, R, t) != S(v, R, t)) same = 0;
                unsigned split = 0; for (unsigned t = 0; t < 4096 && !split; t++) if (S(u, R, t) != S(v, R, t)) split = t;
                ties++; if (k == 3 || ties <= 400){ printf("   length %d tie through %d bits%s: ", R, k, same ? "" : " (hash only!)"); show(u, R); printf(" | "); show(v, R); printf("  first split at high input %u\n", split); } } }
        printf("length %d  windows %ld  distinct answers through %d bits: %ld%s\n", R, m, k, d, (k == 3 && d != m) ? "   <-- THREE BITS FAIL ON WINDOWS" : ""); fflush(stdout); free(G); }
    return 0; }
