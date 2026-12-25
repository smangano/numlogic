/* Exact window counts of the column words of table 1494.
   U(m) = column words of all m-bit strings.  Every r-tick window of every column word, at any depth, is the first r
   letters of a column word, so the set of windows is the closure of U(r-1) under the two one-cell maps.  p(r) is its
   size: no bound of the form "a block of r ticks has at most K values" can have K below p(r).
   Words are packed 2 bits per letter.  strip.py count gives the same 436 at r = 9.
   gcc -O2 -o /tmp/windows claude/review/checks/merged-search/windows.c -lm && /tmp/windows 30 27     (9 s, 1 GB) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64;
static int NEXT[3][2], OUT[3][2];
static u64 *tab; static u64 mask, count;
#define EMPTY (~0ULL)
static inline u64 mix(u64 x){ x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
static int insert(u64 k){ u64 i = mix(k) & mask; while (tab[i] != EMPTY) { if (tab[i] == k) return 0; i = (i + 1) & mask; } tab[i] = k; count++; return 1; }
static inline u64 D(u64 w, int r, int b){ u64 o = 0; for (int i = 0; i < r; i++) { int q = (w >> (2 * i)) & 3; o |= (u64)NEXT[q][b] << (2 * i); b = OUT[q][b]; } return o; }
int main(int argc, char **argv){
    int code = 1494, rmax = argc > 1 ? atoi(argv[1]) : 24, bits = argc > 2 ? atoi(argv[2]) : 26;
    for (int q = 0; q < 3; q++) for (int b = 0; b < 2; b++) { int e = 2 * q + b, row = code; for (int i = 0; i < e; i++) row /= 6; row %= 6; NEXT[q][b] = row / 2; OUT[q][b] = row % 2; }
    u64 cap = 1ULL << bits; mask = cap - 1; tab = malloc(cap * sizeof(u64));
    u64 *stack = malloc(cap / 2 * sizeof(u64));
    u64 *U = malloc((1 << 22) * sizeof(u64)), *V = malloc((1 << 22) * sizeof(u64)); u64 nu = 1; U[0] = 0;   /* U(0) = {A} */
    double prev = 0;
    for (int r = 2; r <= rmax; r++) {
        /* U(r-1) from U(r-2): words of r-1 letters -> D_b, then append A (adds nothing to the packed value) */
        memset(tab, 0xff, cap * sizeof(u64)); count = 0; u64 nv = 0;
        for (u64 i = 0; i < nu; i++) for (int b = 0; b < 2; b++) { u64 w = D(U[i], r - 1, b); if (insert(w)) V[nv++] = w; }
        memcpy(U, V, nv * sizeof(u64)); nu = nv;
        /* closure of U(r-1) under D_0, D_1 on r-letter words; the table already holds U(r-1) */
        u64 top = 0; for (u64 i = 0; i < nu; i++) stack[top++] = U[i];
        while (top) { u64 w = stack[--top]; for (int b = 0; b < 2; b++) { u64 v = D(w, r, b); if (insert(v)) { if (count > cap / 2 - 2) { printf("table full at r=%d\n", r); return 1; } stack[top++] = v; } } }
        printf("r=%d  column words of all %d-bit strings %llu  windows p(r)=%llu  p^(1/r)=%.4f", r, r - 1, (unsigned long long)nu, (unsigned long long)count, pow((double)count, 1.0 / r));
        if (prev > 0) printf("  p(r)/p(r-1)=%.4f", count / prev);
        printf("\n"); fflush(stdout); prev = (double)count;
    }
    return 0;
}
