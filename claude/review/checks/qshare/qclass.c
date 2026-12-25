/* As qfate.c, with the 1494 thread's convention: S_W(j) = number of rule words of W letters with stay >= 18j + 1.
   The class of such a word at period j is the word standing in column 21j - 1 above the start (its first letter is at
   tick 18j - 1; that column is the top of the row at tick 18j).  Words of one class have the same rows above from then on.
   usage: ./qclass W [list]     list: also print every class of the periods after the word is eaten                  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned char u8;
static const u8 SEND[2][3] = {{0,2,0},{1,0,0}};
static const int QW[21] = {1,0,2,1,0,2,1,0,1,0,2,1,0,1,0,2,1,0,1,0,2};
static int W, list;
typedef struct { uint64_t h, r; uint32_t id; uint32_t J; } rec;
static rec *R; static long nR, capR;
static short *STAY; static u8 *WORDS; static long nS, capS;
#define CL 160
static u8 *CW; static long capC;                   /* class word kept per record, for printing */
static uint64_t hash(const u8 *x, int n){ uint64_t h = 1469598103934665603ULL ^ (uint64_t)n * 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < n; i++){ h ^= x[i] + 1; h *= 1099511628211ULL; h ^= h >> 29; } return h; }
static int follows(const u8 *w0, int n){
    u8 a[96], b[96]; memcpy(a, w0, n); u8 *x = a, *y = b; int k = 0;
    for (;;){ int bit = 0, l = -1, want = QW[k % 21];
        for (int i = 0; i < n; i++){ u8 s = x[i]; y[i] = SEND[bit][s]; bit ^= (s != 0); if (l < 0 && y[i]) l = i; }
        if (l < 0) return n <= want;
        if (l != want) return 0;
        n -= l; memmove(y, y + l, n); u8 *t = x; x = y; y = t; k++; } }
static uint64_t KEY[4096];
static void run(const u8 *w0){
    static u8 a[8192], b[8192]; uint64_t rowh[64]; memset(rowh, 0, sizeof rowh); memcpy(a, w0, W); u8 *x = a, *y = b; int n = W, k = 0, t = 1, st;
    if (nS == capS){ capS = capS ? 2 * capS : 1 << 20; STAY = realloc(STAY, capS * sizeof(short)); if (list) WORDS = realloc(WORDS, capS * (long)W); }
    if (list) memcpy(WORDS + nS * (long)W, w0, W);
    for (;;){
        for (int j = (k + 21) / 21; 18 * j - W <= k && j < 64; j++){            /* column k is in the row at tick 18j */
            int lim = 18 * j - t, par = 0; if (lim > n) lim = n; for (int i = 0; i < lim; i++) par ^= (x[i] != 0);
            if (par) rowh[j] ^= KEY[k + W - 18 * j]; }
        if (k % 21 == 20 && 18 * ((k + 1) / 21) + 1 > W){
            if (nR == capR){ capR = capR ? 2 * capR : 1 << 20; R = realloc(R, capR * sizeof(rec)); if (list) CW = realloc(CW, capR * (long)CL); }
            R[nR].h = hash(x, n); R[nR].r = rowh[(k + 1) / 21]; R[nR].id = (uint32_t)nS; R[nR].J = (k + 1) / 21;
            if (list){ memset(CW + nR * (long)CL, 3, CL); memcpy(CW + nR * (long)CL, x, n < CL ? n : CL); }
            nR++; }
        int bit = 0, l = -1, want = QW[k % 21];
        for (int i = 0; i < n; i++){ u8 s = x[i]; y[i] = SEND[bit][s]; bit ^= (s != 0); if (l < 0 && y[i]) l = i; }
        y[n++] = 0;
        if (l < 0 || l > want){ st = t + want; break; }
        if (l < want){ st = t + l; break; }
        t += want; n -= l; memmove(y, y + l, n); u8 *z = x; x = y; y = z; k++;
        if (n > 8000){ st = 30000; break; } }
    STAY[nS++] = (short)st; }
static void rec_(u8 *w, int i, int since){
    if (i && !follows(w, i)) return;
    if (i == W){ run(w); return; }
    if (!i){ w[0] = 1; rec_(w, 1, 0); w[0] = 2; rec_(w, 1, 0); return; }
    w[i] = 0; rec_(w, i + 1, since + 1);
    int g = (since + 1) % 3; if (g){ w[i] = g; rec_(w, i + 1, 0); } }
static long *ORD;
static int cmpu(const void *p, const void *q){ uint64_t a = *(const uint64_t *)p, b = *(const uint64_t *)q; return a < b ? -1 : a > b; }
static int cmp(const void *p, const void *q){ const rec *a = R + *(const long *)p, *b = R + *(const long *)q;
    if (a->J != b->J) return a->J < b->J ? -1 : 1; if (a->h != b->h) return a->h < b->h ? -1 : 1; return 0; }
int main(int argc, char **argv){
    W = atoi(argv[1]); list = argc > 2; u8 w[96];
    { uint64_t z = 88172645463325252ULL; for (int i = 0; i < 4096; i++){ z ^= z << 13; z ^= z >> 7; z ^= z << 17; KEY[i] = z * 0x9E3779B97F4A7C15ULL; } }
    rec_(w, 0, 0);
    ORD = malloc((nR + 1) * sizeof(long)); for (long i = 0; i < nR; i++) ORD[i] = i;
    qsort(ORD, nR, sizeof(long), cmp);
    int best = 0; for (long i = 0; i < nS; i++) if (STAY[i] > best) best = STAY[i];
    printf("W %d  survivors %ld  longest stay %d\n", W, nS, best);
    long i = 0;
    while (i < nR){
        uint32_t J = R[ORD[i]].J; long nrow = 0; long j = i, words = 0, classes = 0, big = 0, w1 = 0, w2 = 0, c1 = 0, c2 = 0, mixed = 0, bigstay = 0;
        while (j < nR && R[ORD[j]].J == J){
            long e = j, m = 0; int smin = 32767, smax = 0;
            while (e < nR && R[ORD[e]].J == J && R[ORD[e]].h == R[ORD[j]].h){ int s = STAY[R[ORD[e]].id]; if (s >= 18 * (int)J + 1){ m++; if (s < smin) smin = s; if (s > smax) smax = s; } e++; }
            if (m){ classes++; words += m; if (smin != smax) mixed++;
                if (m > big){ big = m; bigstay = smax; }
                if (smax >= 18 * (int)(J + 1) + 1){ w1 += m; c1++; } if (smax >= 18 * (int)(J + 2) + 1){ w2 += m; c2++; }
                if (list){ printf("      J %u  %7ld words  stay %3d  ", J, m, smax); for (int q = 0; q < CL && CW[ORD[j] * (long)CL + q] < 3; q++) putchar("ABC"[CW[ORD[j] * (long)CL + q]]); printf("\n"); } }
            j = e; }
        { long cnt = 0; for (long e = i; e < j; e++) if (STAY[R[ORD[e]].id] >= 18 * (int)J + 1) cnt++;
          uint64_t *tmp = malloc((cnt + 1) * sizeof(uint64_t)); cnt = 0; for (long e = i; e < j; e++) if (STAY[R[ORD[e]].id] >= 18 * (int)J + 1) tmp[cnt++] = R[ORD[e]].r;
          qsort(tmp, cnt, sizeof(uint64_t), cmpu); for (long e = 0; e < cnt; e++) if (!e || tmp[e] != tmp[e - 1]) nrow++; free(tmp); }
        if (words) printf("  S(%u) = %ld words (stay >= %d) on %ld rows and %ld classes, largest %ld (stay %ld) | kept one period: %.3f of words, %.3f of classes | two periods: %.3f of words, %.3f of classes%s\n",
               J, words, 18 * J + 1, nrow, classes, big, bigstay, (double)w1 / words, (double)c1 / classes, (double)w2 / words, (double)c2 / classes, mixed ? "  [classes with mixed stays: check]" : "");
        i = j; }
    return 0; }
