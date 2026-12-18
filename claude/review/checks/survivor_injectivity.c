/* Is x -> T^i x injective on n-bit seeds that survive i ticks?  (plus map)
 *
 * T x = x/2 or (3x+1)/2.  A seed x > 1 of width n "survives i ticks" when
 * T^j x >= x for every 1 <= j <= i.  Question: for fixed n and 1 <= i <= n,
 * can two distinct n-bit survivors of i ticks have the same T^i x?
 *
 * Method.  Seeds are visited in increasing order.  Each seed's orbit is stored
 * up to its first drop below the start, capped at its width.  A seed is then
 * compared with the previous W seeds at every tick both survive.  The note's
 * fibre lemma says two colliding seeds differ by at most i <= n <= 32, so
 * W = 64 is twice what the lemma needs.  The lemma-free check for widths up to
 * 24 (survivor_injectivity_small.py) sorts all endpoints and uses no window.
 *
 * Usage: survivor_injectivity MAXWIDTH [nosurvive | MINWIDTH]
 * A numeric second argument starts at that width, so widths can run in parallel.
 * With "nosurvive" the survival condition is dropped and orbits are kept for
 * width-many ticks, which must find collisions (a test that the code can).
 * Imports nothing from the repository.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define W 64
#define CAP 33
static uint64_t orb[W][CAP];
static int len[W];

int main(int argc, char **argv) {
    int maxw = argc > 1 ? atoi(argv[1]) : 32;
    int nosurvive = argc > 2 && !strcmp(argv[2], "nosurvive");
    int minw = (argc > 2 && !nosurvive) ? atoi(argv[2]) : 2;
    uint64_t pairs = 0, hits = 0, surv[CAP + 1];
    memset(surv, 0, sizeof surv);
    memset(len, 0, sizeof len);
    for (int n = minw; n <= maxw; n++) {
        uint64_t lo = 1ull << (n - 1), hi = 1ull << n, widthhits = 0;
        for (int s = 0; s < W; s++) len[s] = 0;      /* never compare across widths */
        for (uint64_t x = lo; x < hi; x++) {
            int s = (int)(x % W), L = 0;
            uint64_t y = x;
            while (L < n) {
                y = (y & 1) ? (3 * y + 1) >> 1 : y >> 1;
                if (!nosurvive && y < x) break;
                orb[s][++L] = y;
            }
            len[s] = L;
            if (L == n) surv[n]++;
            for (int d = 1; d < W && L >= 1; d++) {
                int p = (int)((x - d) % W);
                int m = len[p] < L ? len[p] : L;
                if (x - d < lo || m < 1) continue;
                pairs++;
                for (int i = 1; i <= m; i++)
                    if (orb[s][i] == orb[p][i]) {
                        hits++; widthhits++;
                        if (widthhits <= 8)
                            printf("COLLISION width %d tick %d seeds %llu %llu endpoint %llu\n", n, i,
                                   (unsigned long long)(x - d), (unsigned long long)x,
                                   (unsigned long long)orb[s][i]);
                        break;
                    }
            }
        }
        if (n >= 28 || n == maxw) {
            printf("width %2d done: n-tick survivors %llu, collisions at this width %llu\n",
                   n, (unsigned long long)surv[n], (unsigned long long)widthhits);
            fflush(stdout);
        }
    }
    printf("widths %d..%d, window %d, %s: pairs compared %llu, collisions %llu\n", minw, maxw, W,
           nosurvive ? "survival NOT required" : "survival required",
           (unsigned long long)pairs, (unsigned long long)hits);
    return 0;
}
