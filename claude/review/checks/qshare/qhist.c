/* Full distribution of stays on Q for rule words of W letters (my own code; same model as qfate.c).
   Prints, for every tick T > W, the number of words with stay >= T (only where it changes), so that the share kept
   over any 36 ticks can be read off for every phase, not only for the period starts 18j + 1.
   usage: ./qhist W                                                                                                  */
#include <stdio.h>
#include <string.h>
typedef unsigned char u8;
static const u8 SEND[2][3] = {{0,2,0},{1,0,0}};
static const int QW[21] = {1,0,2,1,0,2,1,0,1,0,2,1,0,1,0,2,1,0,1,0,2};
static int W; static long hist[8192], nS;
static int follows(const u8 *w0, int n){
    u8 a[96], b[96]; memcpy(a, w0, n); u8 *x = a, *y = b; int k = 0;
    for (;;){ int bit = 0, l = -1, want = QW[k % 21];
        for (int i = 0; i < n; i++){ u8 s = x[i]; y[i] = SEND[bit][s]; bit ^= (s != 0); if (l < 0 && y[i]) l = i; }
        if (l < 0) return n <= want;
        if (l != want) return 0;
        n -= l; memmove(y, y + l, n); u8 *t = x; x = y; y = t; k++; } }
static int stay(const u8 *w0){
    static u8 a[8192], b[8192]; memcpy(a, w0, W); u8 *x = a, *y = b; int n = W, k = 0, t = 1;
    for (;;){ int bit = 0, l = -1, want = QW[k % 21];
        for (int i = 0; i < n; i++){ u8 s = x[i]; y[i] = SEND[bit][s]; bit ^= (s != 0); if (l < 0 && y[i]) l = i; }
        y[n++] = 0;
        if (l < 0 || l > want) return t + want;
        if (l < want) return t + l;
        t += want; n -= l; memmove(y, y + l, n); u8 *z = x; x = y; y = z; k++; if (n > 8000) return 8191; } }
static void rec_(u8 *w, int i, int since){
    if (i && !follows(w, i)) return;
    if (i == W){ hist[stay(w)]++; nS++; return; }
    if (!i){ w[0] = 1; rec_(w, 1, 0); w[0] = 2; rec_(w, 1, 0); return; }
    w[i] = 0; rec_(w, i + 1, since + 1);
    int g = (since + 1) % 3; if (g){ w[i] = g; rec_(w, i + 1, 0); } }
int main(int argc, char **argv){
    sscanf(argv[1], "%d", &W); u8 w[96]; rec_(w, 0, 0);
    printf("W %d survivors %ld deaths", W, nS);
    for (int T = 0; T < 8192; T++) if (hist[T]) printf(" %d:%ld", T, hist[T]);
    printf("\n"); return 0; }
