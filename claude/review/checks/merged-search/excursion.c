/* Copy-flip tables 1494, 14031, 18015: brute-force control for merged.py.

       gcc -O2 -o /tmp/excursion claude/review/checks/merged-search/excursion.c && /tmp/excursion N0 N1 [CODE]

   For every input x of exactly n bits, N0 <= n <= N1: follow the orbit until its width first drops below n, or until it
   closes a cycle without doing so, and record the largest width seen.  Prints the largest excursion H above n and the
   number of inputs by excursion height, in the format of merged.py. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static int Q0 = 0;
static inline u128 tick(u128 x) {
    u128 y = 0; int q = Q0, i = 0;
    while ((x >> i) || q) {
        int b = (int)((x >> i) & 1), o;
        if (q == 0) { o = b; q = b ? 1 : 0; }
        else if (q == 1) { o = b ^ 1; q = o ? 2 : 0; }
        else { o = b ^ 1; q = 0; }
        if (o) y |= (u128)1 << i;
        i++;
    }
    return y >> 1;
}
static inline int width(u128 x) { int w = 0; while (x) { w++; x >>= 1; } return w; }
int main(int argc, char **argv) {
    int n0 = atoi(argv[1]), n1 = atoi(argv[2]), code = argc > 3 ? atoi(argv[3]) : 1494;
    Q0 = code == 1494 ? 0 : code == 14031 ? 1 : 2;
    for (int n = n0; n <= n1; n++) {
        long cnt[128]; memset(cnt, 0, sizeof cnt);
        int H = 0;
        for (uint64_t x = (uint64_t)1 << (n - 1); x < ((uint64_t)1 << n); x++) {
            u128 y = x, saved = x; long power = 1, lam = 0; int M = n;
            while (1) {
                y = tick(y);
                int w = width(y);
                if (w < n) break;
                if (w > M) M = w;
                if (y == saved) break;
                if (++lam == power) { saved = y; power *= 2; lam = 0; }
            }
            cnt[M - n]++;
            if (M - n > H) H = M - n;
        }
        printf("%d n=%2d  H=%2d  counts by height:", code, n, H);
        for (int h = 0; h <= H; h++) printf(" %ld", cnt[h]);
        printf("\n"); fflush(stdout);
    }
    return 0;
}
