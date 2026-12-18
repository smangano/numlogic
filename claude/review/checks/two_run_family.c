/* Do actual shortcut-Collatz orbits contain members of Codex's two-run test
 * family (board, 2026-12-17 21:02)?
 *
 * Low-first words:  x = P 1^a 0^b 1   ->   y = P 1^(a+g) 0^(b+h) 1,   g,h > 0,
 * where P is empty or ends in 0 (so the run 1^a is maximal).  In ordinary
 * binary x reads  1 0^b 1^a P~ .  We enumerate every x below 2^MAXBITS that
 * has this shape with a,b >= 1, follow its orbit for DEPTH ticks, and report
 * every later iterate y with the same P (same length and bits) and strictly
 * longer runs in both places.
 *
 * Usage: two_run_family MAXBITS DEPTH
 * Imports nothing from the repository.  Iterates above 2^62 are abandoned.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static inline int width(uint64_t v) { return 64 - __builtin_clzll(v); }

/* parse v = 1 0^b 1^a P~ ; returns 0 if not of that shape with a,b>=1 */
static inline int parse(uint64_t v, int *p, int *a, int *b, uint64_t *P) {
    int w = width(v);
    uint64_t r = v - (1ULL << (w - 1));
    if (r == 0) return 0;
    int wr = width(r);
    *b = w - 1 - wr;
    if (*b < 1) return 0;
    uint64_t inv = (~r) & ((1ULL << wr) - 1);       /* zeros of r become ones */
    int wi = inv ? width(inv) : 0;
    *a = wr - wi;                                   /* leading ones of r */
    *p = wi;                                        /* remaining bits, top one is 0 */
    *P = r & ((wi ? (1ULL << wi) : 1ULL) - 1);
    return 1;
}

int main(int argc, char **argv) {
    int maxbits = argc > 1 ? atoi(argv[1]) : 24, depth = argc > 2 ? atoi(argv[2]) : 100;
    uint64_t seeds = 0, hits = 0, hits2 = 0, hits6 = 0;
    for (uint64_t x = 5; x < (1ULL << maxbits); x++) {
        int p, a, b; uint64_t P;
        if (!parse(x, &p, &a, &b, &P)) continue;
        seeds++;
        uint64_t y = x, mask = (p ? (1ULL << p) : 1ULL) - 1;
        for (int t = 1; t <= depth; t++) {
            y = (y & 1) ? (3 * y + 1) / 2 : y / 2;
            if (y >> 62) break;
            if (y <= x || (y & mask) != P) continue;
            int p2, a2, b2; uint64_t P2;
            if (!parse(y, &p2, &a2, &b2, &P2)) continue;
            if (p2 != p || P2 != P || a2 <= a || b2 <= b) continue;
            int g = a2 - a, h = b2 - b;
            hits++;
            int al2 = (g % 2 == 0 && h % 2 == 0 && a >= 2 && b >= 2);
            int al6 = (g % 6 == 0 && h % 6 == 0 && a >= 3 && b >= 3);
            hits2 += al2; hits6 += al6;
            if (hits <= 12 || al2 || al6)
                printf("x=%llu tick=%d y=%llu  p=%d a=%d b=%d  g=%d h=%d%s%s\n",
                       (unsigned long long)x, t, (unsigned long long)y, p, a, b, g, h,
                       al2 ? "  [Q=2 aligned]" : "", al6 ? "  [Q=3 aligned]" : "");
        }
    }
    printf("seeds of the shape below 2^%d: %llu, depth %d\n", maxbits, (unsigned long long)seeds, depth);
    printf("members found: %llu; with a,b>=2 and g,h even: %llu; with a,b>=3 and 6|g,h: %llu\n",
           (unsigned long long)hits, (unsigned long long)hits2, (unsigned long long)hits6);
    return 0;
}
