/* Longest stay on Q = SGG SGG SGGG SGGG SGGG over ALL words of W letters that obey the gap rule
   (notes/1494-columns.md, Section 7).  The machine above the input is  Psi(w) = cell(w, 0) . A  with its leading A
   removed; the word plays the part of the column word of an input of W bits whose top first reaches column W at
   tick 1.  Real inputs give a subset of these words, so the result is an upper bound for the exact L(W) of
   qwidth.py, by plain enumeration and with no solver.

   gcc -O2 -o qstay qstay.c
   ./qstay WLO WHI        2..36: 10 s;  37..42: 2.5 min;  each further letter costs about 1.7 times more

   A word is kept while its prefix does not contradict Q as far as it decides the waits ("survivors"); every
   survivor is then run with the bottom.  Second line: how many words stay at least L ticks, for L = 1, 19, 37, ... */
#include <stdio.h>
#include <string.h>
typedef unsigned char u8;
static const u8 SEND[2][3] = {{0,2,0},{1,0,0}};
static const int QW[21] = {1,0,2,1,0,2,1,0,1,0,2,1,0,1,0,2,1,0,1,0,2};
static int W; static long nsurv; static int best; static u8 bestw[80]; static long hist[4096];
static int follows(const u8 *w0, int n){            /* prefix never contradicts Q, as far as it decides */
    u8 a[80], b[80]; memcpy(a, w0, n); u8 *x = a, *y = b; int k = 0;
    for (;;){
        int bit = 0, l = -1, want = QW[k % 21];
        for (int i = 0; i < n; i++){ u8 s = x[i]; y[i] = SEND[bit][s]; bit ^= (s != 0); if (l < 0 && y[i]) l = i; }
        if (l < 0) return n <= want;
        if (l != want) return 0;
        n -= l; memmove(y, y + l, n); u8 *t = x; x = y; y = t; k++;
    }
}
static int stay(const u8 *w0){                      /* ticks on Q with the bottom: Psi(w) = strip(cell(w,0).A) */
    static u8 a[8192], b[8192]; memcpy(a, w0, W); u8 *x = a, *y = b; int n = W, k = 0, tick = 1;
    for (;;){
        int bit = 0, l = -1, want = QW[k % 21];
        for (int i = 0; i < n; i++){ u8 s = x[i]; y[i] = SEND[bit][s]; bit ^= (s != 0); if (l < 0 && y[i]) l = i; }
        y[n] = 0; n++;
        if (l != want) return tick + ((l < 0 || l > want) ? want : l);
        tick += want; n -= l; memmove(y, y + l, n); u8 *t = x; x = y; y = t; k++;
        if (n > 8000) return -1;
    }
}
static void rec(u8 *w, int i, int since){
    if (i && !follows(w, i)) return;
    if (i == W){ int L = stay(w); nsurv++; if (L >= 0 && L < 4096) hist[L]++; if (L > best){ best = L; memcpy(bestw, w, W); } return; }
    w[i] = 0; if (i) rec(w, i + 1, since + 1);
    if (!i){ w[0] = 1; rec(w, 1, 0); w[0] = 2; rec(w, 1, 0); return; }
    int g = (since + 1) % 3; if (g){ w[i] = g; rec(w, i + 1, 0); }
}
int main(int argc, char **argv){
    int lo = 0, hi = 0; sscanf(argv[1], "%d", &lo); sscanf(argv[2], "%d", &hi);
    for (W = lo; W <= hi; W++){
        u8 w[80]; nsurv = 0; best = 0; memset(hist, 0, sizeof hist);
        rec(w, 0, 0);
        printf("W %2d  survivors %9ld  longest stay %4d ticks (%.2f W)  ", W, nsurv, best, (double)best / W);
        for (int i = 0; i < W; i++) putchar("ABC"[bestw[i]]);
        printf("\n   words with stay >= L:"); { long c = 0; long cum[4096]; for (int L = 4095; L >= 0; L--){ c += hist[L]; cum[L] = c; } for (int L = 1; L <= best; L += 18) printf(" %d:%ld", L, cum[L]); } printf("\n"); fflush(stdout);
    }
    return 0;
}
