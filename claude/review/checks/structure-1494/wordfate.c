/* Machine 1494 above the input as one map on words (notes/1494-columns.md, Section 6):
       Psi(w) = cell(w, 0) . A  with its leading A removed.
   Enumerates every word of a given length whose first letter is not A, either all of them or those that obey the
   gap rule, and follows each until it dies (empty word) or repeats (Brent's cycle detection).

   gcc -O2 -o wordfate wordfate.c
   ./wordfate rule WMIN WMAX [STEPCAP]     words that obey the gap rule   (24 letters: 4 s; 30 letters: 8 min)
   ./wordfate all  WMIN WMAX [STEPCAP]     all words                      (13 letters: 1 s; 16 letters: 40 s)

   Per length: number of words, how many die, how many reach a cycle, how many hit the step cap (never seen),
   the longest word reached, the largest number of steps until detection, and the cycle periods with counts. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL 8192
typedef unsigned char u8;
static const u8 SEND[2][3] = {{0,2,0},{1,0,0}};
static long cap = 2000000; static int rule = 1;
static int step(const u8 *w, int n, u8 *o){
    int bit = 0, k = 0, on = 0;
    for (int i = 0; i < n; i++){ u8 s = w[i], r = SEND[bit][s]; bit ^= (s != 0); if (!on){ if (!r) continue; on = 1; } o[k++] = r; }
    if (on) o[k++] = 0;
    return k;
}
static long nw, ndead, ncyc, ncap, maxsteps; static int maxpeak; static u8 best[64]; static int W;
static long percount[64];
static void fate(const u8 *w0){
    static u8 a[MAXL], b[MAXL], ref[MAXL];
    u8 *x = a, *y = b; int n = W, refn = W, peak = W; long power = 1, lam = 0, steps = 0;
    memcpy(x, w0, W); memcpy(ref, w0, W);
    for (;;){
        int m = step(x, n, y); u8 *t = x; x = y; y = t; n = m; steps++; lam++;
        if (n > peak) peak = n;
        if (n == 0){ ndead++; break; }
        if (n == refn && !memcmp(x, ref, n)){ ncyc++; if (lam < 64) percount[lam]++; break; }
        if (steps >= cap || n > MAXL - 8){ ncap++; printf("  capped: "); for (int i = 0; i < W; i++) putchar("ABC"[w0[i]]); printf(" steps %ld length %d\n", steps, n); break; }
        if (lam == power){ power *= 2; lam = 0; memcpy(ref, x, n); refn = n; }
    }
    nw++; if (steps > maxsteps) maxsteps = steps;
    if (peak > maxpeak){ maxpeak = peak; memcpy(best, w0, W); }
}
static void rec(u8 *w, int i, int since){
    if (i == W){ fate(w); return; }
    w[i] = 0; rec(w, i + 1, since + 1);
    if (rule){ int g = (since + 1) % 3; if (g){ w[i] = g; rec(w, i + 1, 0); } }
    else { w[i] = 1; rec(w, i + 1, 0); w[i] = 2; rec(w, i + 1, 0); }
}
int main(int argc, char **argv){
    if (argc < 4){ fprintf(stderr, "usage: wordfate rule|all WMIN WMAX [STEPCAP]\n"); return 1; }
    rule = !strcmp(argv[1], "rule");
    int lo = atoi(argv[2]), hi = atoi(argv[3]); if (argc > 4) cap = atol(argv[4]);
    for (W = lo; W <= hi; W++){
        nw = ndead = ncyc = ncap = maxsteps = 0; maxpeak = 0; memset(percount, 0, sizeof percount);
        u8 w[64]; for (int f = 1; f <= 2; f++){ w[0] = f; rec(w, 1, 0); }
        printf("W %2d words %8ld dead %8ld cycling %7ld capped %ld peak %3d (+%d) longest %ld  best ", W, nw, ndead, ncyc, ncap, maxpeak, maxpeak - W, maxsteps);
        for (int i = 0; i < W; i++) putchar("ABC"[best[i]]);
        printf("  periods:"); for (int p = 1; p < 64; p++) if (percount[p]) printf(" %d:%ld", p, percount[p]);
        printf("\n"); fflush(stdout);
    }
    return 0;
}
