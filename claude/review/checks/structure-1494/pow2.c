/* Orbit of 2^k under the tick of 1494 (notes/1494-columns.md, Section 6).
   The input 2^k is a single 1 with k zeros below it; in column words it is B^(k+1) A.

   gcc -O2 -o pow2 pow2.c
   ./pow2 KLO KHI [STEP]      one line per k: ticks until the cycle is detected (Brent), largest width and the
                              tick at which it is reached, and the fate (dies, or the period and width of the cycle)
   k = 0..700: 2 s; k = 701..2000: 1 min.  Summarise with:  ./pow2 0 700 | awk '{print $8, $9}' | sort | uniq -c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned char u8;
static u8 *buf, *ref; static long cap;
int main(int argc, char **argv){
    int klo = atoi(argv[1]), khi = atoi(argv[2]), stepk = argc > 3 ? atoi(argv[3]) : 1;
    for (int k = klo; k <= khi; k += stepk){
        cap = 200L * (k + 50) + 100000; buf = calloc(cap + 2 * k + 4096, 1); ref = malloc(8 * (k + 600));
        long lo = 0, hi = k + 1, steps = 0, lam = 0, power = 1, refn; int peak = k + 1, peakt = 0, ok = 0;
        buf[k] = 1; memcpy(ref, buf, k + 1); refn = k + 1;
        while (steps < cap){
            int s = 0; long i = lo;
            for (; i < hi || s; i++){ u8 b = buf[i], o = s ? !b : b; buf[i] = o; s = o ? (s + 1) % 3 : 0; }
            if (i > hi) hi = i;
            lo++; while (hi > lo && !buf[hi - 1]) hi--;
            steps++; lam++;
            long w = hi - lo; if (w > peak){ peak = w; peakt = steps; }
            if (w == 0){ ok = 1; printf("%5d  ticks %8ld  peak %6d at %7d  dies\n", k, steps, peak, peakt); break; }
            if (w == refn && !memcmp(buf + lo, ref, w)){ ok = 1; printf("%5d  ticks %8ld  peak %6d at %7d  period %ld width %ld\n", k, steps, peak, peakt, lam, w); break; }
            if (lam == power){ power *= 2; lam = 0; if (w > 8 * (k + 600)) break; memcpy(ref, buf + lo, w); refn = w; }
        }
        if (!ok) printf("%5d  NOT RESOLVED within %ld ticks, peak %d\n", k, steps, peak);
        free(buf); free(ref); fflush(stdout);
    }
    return 0;
}
