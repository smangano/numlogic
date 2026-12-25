/* Convention check for the sandwich of notes/1494-columns.md, Section 7 (my own code, independent of qstay.c).
   For every input x of exactly n bits: M(x) = number of ticks the width follows Q = SGG SGG SGGG SGGG SGGG from tick 0,
   and stay(w) for w = the column word u_n(x) from tick 1 on, run under Psi with the wait pattern of Q.
   Expected: whenever M(x) >= 2 the word is defined (first event of column n at tick 1) and stay(w) = M(x).          */
#include <stdio.h>
#include <string.h>
typedef unsigned __int128 u128;
static const int NEXT[3][2] = {{0,1},{2,0},{0,0}}, OUT[3][2] = {{0,1},{1,0},{1,0}};
static const int SEND[2][3] = {{0,2,0},{1,0,0}};
static const int QM[18] = {-2,1,1,-2,1,1,-2,1,1,1,-2,1,1,1,-2,1,1,1};
static const int QW[21] = {1,0,2,1,0,2,1,0,1,0,2,1,0,1,0,2,1,0,1,0,2};
static int width(u128 x){ int w = 0; while (x){ w++; x >>= 1; } return w; }
static u128 tick(u128 x){ int w = width(x), q = 0; u128 y = 0;
    for (int p = 0; p < w + 2; p++){ int b = (int)((x >> p) & 1); y |= (u128)OUT[q][b] << p; q = NEXT[q][b]; }
    return y >> 1; }
static int moves(u128 x){ int t = 0, w = width(x);
    for (;;){ u128 y = tick(x); int v = width(y); if (v - w != QM[t % 18]) return t; x = y; w = v; t++; if (t > 5000) return -1; } }
static int stay(const unsigned char *w0, int W){            /* first tick at which the first events leave the pattern of Q */
    static unsigned char a[4096], b[4096]; memcpy(a, w0, W); unsigned char *x = a, *y = b; int n = W, k = 0, t = 1;
    for (;;){ int bit = 0, l = -1, want = QW[k % 21];
        for (int i = 0; i < n; i++){ int s = x[i]; y[i] = SEND[bit][s]; bit ^= (s != 0); if (l < 0 && y[i]) l = i; }
        y[n++] = 0;
        if (l < 0 || l > want) return t + want;
        if (l < want) return t + l;
        t += want; n -= l; memmove(y, y + l, n); unsigned char *z = x; x = y; y = z; k++; if (n > 4000) return -1; } }
int main(int argc, char **argv){
    int lo, hi; sscanf(argv[1], "%d", &lo); sscanf(argv[2], "%d", &hi);
    for (int n = lo; n <= hi; n++){
        long bad = 0, defined = 0, big = 0, undefined_big = 0, extra = 0; int L = 0, LR = 0; unsigned long long argL = 0;
        for (unsigned long long x = 1ULL << (n - 1); x < (1ULL << n); x++){
            int M = moves(x); if (M > L){ L = M; argL = x; }
            unsigned char u[80], v[80]; int len = 1; u[0] = 0;
            for (int s = 0; s < n; s++){ int bit = (int)((x >> s) & 1);
                for (int i = 0; i < len; i++){ int q = u[i]; v[i] = SEND[bit][q]; bit ^= (q != 0); }
                v[len++] = 0; memcpy(u, v, len); }
            int def = (u[0] == 0 && u[1] != 0), S = def ? stay(u + 1, n) : -1;
            if (def){ defined++; if (S > LR) LR = S; }
            if (M >= 2){ big++; if (!def) undefined_big++; else if (S != M) bad++; }
            else if (def && S != M) extra++;
        }
        printf("n %2d  L(n) %3d at 0x%llx  longest word stay over real inputs %3d  inputs with M>=2: %ld (word undefined %ld, stay != M: %ld)  words defined %ld, of them M<2 and stay != M: %ld\n",
               n, L, argL, LR, big, undefined_big, bad, defined, extra);
    }
    return 0;
}
