/*
 * LatticePaperChecks.c -- two small direct checks quoted in
 * paper/lattice-cycles.tex.  Neither is part of a proof; both use only the
 * definition of the map and none of the reductions in the paper.
 *
 * Build:  cc -O2 -fopenmp -o /tmp/lattice-checks experiments/LatticePaperChecks.c
 *
 *   /tmp/lattice-checks census D B
 *       Iterates every sorted D-tuple (D <= 4) with entries in [-B, B] until
 *       it closes a cycle, exceeds 4e12 in absolute value or runs 20000
 *       steps.  Prints the number of distinct cycles reached, by least
 *       period, up to permutation of coordinates and choice of phase.  The
 *       result is a lower bound for each count, since a cycle that no start
 *       in the box reaches is not seen.
 *
 *   /tmp/lattice-checks box Q M
 *       Iterates every nonempty set of distinct values in {-M, ..., -1} for
 *       Q steps and reports how many first return to their start at exactly
 *       step Q.  The paper uses (Q, M) = (84, 16) and (103, 19).
 *
 * The map: if every entry is even, halve every entry; otherwise send each
 * entry x to (3x + (x mod 2))/2 with remainder in {0, 1}.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 big;
#define MAXD 4
#define CAP ((big)4000000000000LL)
#define MAXSTEPS 20000

static int D;

static void step(big *z, int d)
{
    int odd = 0;
    for (int i = 0; i < d; i++) odd |= (int)(z[i] & 1);
    for (int i = 0; i < d; i++)
        z[i] = odd ? (3 * z[i] + (z[i] & 1)) / 2 : z[i] / 2;
}

static int cmp(const big *a, const big *b, int d)
{
    for (int i = 0; i < d; i++) {
        if (a[i] < b[i]) return -1;
        if (a[i] > b[i]) return 1;
    }
    return 0;
}

typedef struct { int per; long long v[MAXD]; } Cyc;

static int cmpc(const void *a, const void *b)
{
    const Cyc *x = a, *y = b;
    if (x->per != y->per) return x->per - y->per;
    for (int i = 0; i < D; i++) {
        if (x->v[i] < y->v[i]) return -1;
        if (x->v[i] > y->v[i]) return 1;
    }
    return 0;
}

/* Follow one start; on a cycle, store its least sorted tuple over the lap.
 * Both branches preserve the order of the entries, so a sorted start stays
 * sorted and no sorting is needed. */
static int follow(const long long *start, Cyc *out)
{
    big z[MAXD], saved[MAXD], best[MAXD];
    long long power = 1, lam = 0;
    for (int i = 0; i < D; i++) saved[i] = z[i] = start[i];
    for (int steps = 0; steps < MAXSTEPS; steps++) {
        step(z, D);
        lam++;
        for (int i = 0; i < D; i++)
            if (z[i] > CAP || z[i] < -CAP) return 0;
        if (!cmp(z, saved, D)) {
            memcpy(best, z, sizeof best);
            for (long long i = 1; i < lam; i++) {
                step(z, D);
                if (cmp(z, best, D) < 0) memcpy(best, z, sizeof best);
            }
            out->per = (int)lam;
            for (int i = 0; i < MAXD; i++) out->v[i] = i < D ? (long long)best[i] : 0;
            return 1;
        }
        if (lam == power) { memcpy(saved, z, sizeof saved); power *= 2; lam = 0; }
    }
    return 0;
}

static int census(int B, int list)
{
    Cyc *all = NULL;
    size_t na = 0, ca = 0;
#pragma omp parallel
    {
        size_t nl = 0, cl = 1024;
        Cyc *loc = malloc(cl * sizeof *loc);
#pragma omp for schedule(dynamic, 1)
        for (int a = -B; a <= B; a++) {
            long long s[MAXD];
            s[0] = a;
            for (int i = 1; i < D; i++) s[i] = s[i - 1];
            /* odometer over the remaining sorted entries */
            for (;;) {
                Cyc c;
                if (follow(s, &c)) {
                    int dup = 0;
                    for (size_t i = nl; i-- > 0 && !dup;) dup = !cmpc(&loc[i], &c);
                    if (!dup) {
                        if (nl == cl) loc = realloc(loc, (cl *= 2) * sizeof *loc);
                        loc[nl++] = c;
                    }
                }
                int k = D - 1;
                while (k >= 1 && s[k] == B) k--;
                if (k < 1) break;
                s[k]++;
                for (int i = k + 1; i < D; i++) s[i] = s[k];
            }
        }
#pragma omp critical
        {
            if (na + nl > ca) all = realloc(all, (ca = 2 * (na + nl)) * sizeof *all);
            memcpy(all + na, loc, nl * sizeof *loc);
            na += nl;
        }
        free(loc);
    }
    qsort(all, na, sizeof *all, cmpc);
    size_t m = 0;
    for (size_t i = 0; i < na; i++)
        if (i == 0 || cmpc(&all[i], &all[i - 1])) all[m++] = all[i];
    printf("dimension %d, box [-%d, %d]: %zu cycles reached\n", D, B, B, m);
    for (size_t i = 0; i < m;) {
        size_t j = i;
        while (j < m && all[j].per == all[i].per) j++;
        printf("period %d: %zu\n", all[i].per, j - i);
        i = j;
    }
    if (list)
        for (size_t i = 0; i < m; i++) {
            printf("%d:", all[i].per);
            for (int k = 0; k < D; k++) printf(" %lld", all[i].v[k]);
            printf("\n");
        }
    return 0;
}

static int box(int q, int M)
{
    unsigned long long hits = 0, early = 0, none = 0;
    if (M > 30) { fprintf(stderr, "M too large\n"); return 2; }
#pragma omp parallel for schedule(dynamic, 4096) reduction(+ : hits, early, none)
    for (unsigned long mask = 1; mask < (1ul << M); mask++) {
        big z[32], s[32];
        int d = 0, first = 0;
        for (int i = 0; i < M; i++)
            if (mask >> i & 1) s[d] = z[d] = -(big)(i + 1), d++;
        for (int t = 1; t <= q && !first; t++) {
            step(z, d);
            if (!cmp(z, s, d)) first = t;
        }
        if (first == q) hits++;
        else if (first) early++;
        else none++;
    }
    printf("q=%d, nonempty subsets of {-%d..-1}: first return at q: %llu, "
           "earlier: %llu, none by q: %llu\n", q, M, hits, early, none);
    return hits != 0;
}

int main(int argc, char **argv)
{
    if (argc >= 4 && !strcmp(argv[1], "census")) {
        D = atoi(argv[2]);
        if (D < 1 || D > MAXD) { fprintf(stderr, "D must be 1..%d\n", MAXD); return 2; }
        return census(atoi(argv[3]), argc > 4);
    }
    if (argc == 4 && !strcmp(argv[1], "box")) return box(atoi(argv[2]), atoi(argv[3]));
    fprintf(stderr, "usage: %s census D B [list] | box Q M\n", argv[0]);
    return 2;
}
