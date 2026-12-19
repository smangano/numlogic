/*
 * Checks for the "frozen" one-AND ring family (board, 2026-12-19, reply to
 * Codex's 08:23 and 08:25 posts on how late the first failure can be).
 *
 * The family.  Each cell holds its bit s and light-cone registers
 * R_k = s(i+k, t-|k|) for the tap offsets k in [lo, hi], k != 0
 * (R_{+1} copies the right neighbour's s, R_{+k} copies the right
 * neighbour's R_{+(k-1)}, and symmetrically on the left).  The update is
 *
 *     s' = s AND ( c_0 s  XOR  sum_{k != 0} c_k R_k ),
 *
 * one AND, at most (number of taps - 1) XORs, and 1 + (hi - lo) bits per
 * cell when lo <= 0 <= hi.  The bit s never turns on, so on a cycle it is
 * constant and every register holds a copy of it.  Nonzero cycles on a ring
 * of width N are therefore exactly the nonzero N-periodic s with
 *
 *     s_i = 1  implies  sum_k c_k s_{i+k} is odd          (indices mod N).
 *
 * Claim checked here: the first failing width is the least N such that
 * u^N - 1 does not divide c(u) = sum_k c_k u^k over GF(2), i.e. the least N
 * at which the folded tap pattern c mod N is nonzero.  One direction is
 * immediate (a zero fold makes the parity identically 0).  The other needs
 * the witness lemma: every nonzero K in Z_N admits a nonempty S with
 * |S cap (i+K)| odd for all i in S.  "lemma" mode checks it exhaustively.
 *
 * Build:  gcc -O2 -o /tmp/frozen claude/review/checks/frozen_one_and.c
 * Modes:
 *   census LO HI CAP   first failing width of every nonzero tap set on
 *                      [LO,HI], by direct search for surviving patterns
 *                      up to width CAP; prints the maximum and a histogram.
 *   claim  LO HI CAP   compares that width with the least nonzero fold.
 *   lemma  NMAX        witness lemma for every nonzero K in Z_N, N <= NMAX.
 *   sim    Q NMAX TAPS simulates the full register ring (one-sided taps
 *                      0..Q) from every start on widths up to NMAX.
 *
 * Expected output (about 2 minutes in total on one core):
 *   census 0 22 16  -> max first width 9, histogram 1:4194304 2:2097152
 *                      3:1572864 4:393216 5:122880 6:6144 7:2016 8:30 9:1
 *   census -8 8 22  -> max first width 7
 *   claim  0 22 16  -> 8388607 rules, 0 mismatches
 *   claim  -8 8 16  -> 131071 rules, 0 mismatches
 *   lemma  16       -> 0 tap sets without a witness at every N <= 16
 *   sim 4 5 0 1 3 4 -> widths 1-3 all die; width 4 has 2880 surviving starts
 * The census maxima first reach 3,4,...,10 at spans 2,4,6,10,12,18,22,28,
 * which are T(b) = phi(1)+...+phi(b) for b = 2..9, the degree of
 * lcm(u^n - 1 : n <= b).  The unique extremal rule at span 28 is that lcm.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int lo, hi, cap;

/* bit r of the result is s_{(i+r) mod N} */
static uint32_t rot(uint32_t s, int i, int N) {
    if (i == 0) return s;
    uint32_t m = (N == 32) ? 0xffffffffu : ((1u << N) - 1);
    return ((s >> i) | (s << (N - i))) & m;
}

static int survives(uint32_t s, uint32_t K, int N) {
    uint32_t t = s;
    while (t) {
        int i = __builtin_ctz(t);
        t &= t - 1;
        if (!(__builtin_popcount(rot(s, i, N) & K) & 1)) return 0;
    }
    return 1;
}

static uint32_t fold(uint64_t c, int N) {
    uint32_t f = 0;
    for (int k = lo; k <= hi; k++)
        if ((c >> (k - lo)) & 1) f ^= 1u << (((k % N) + N) % N);
    return f;
}

static int first_width(uint64_t c) {
    for (int N = 1; N <= cap; N++) {
        uint32_t K = fold(c, N), top = (1u << N) - 1;
        for (uint32_t s = 1; s <= top; s++)
            if (survives(s, K, N)) return N;
    }
    return 0; /* none up to cap */
}

static int first_nonzero_fold(uint64_t c) {
    for (int N = 1; N <= cap; N++)
        if (fold(c, N)) return N;
    return 0;
}

static void census(void) {
    uint64_t total = 1ull << (hi - lo + 1);
    long hist[33] = {0};
    int best = -1;
    uint64_t bestc = 0;
    for (uint64_t c = 1; c < total; c++) {
        int w = first_width(c);
        hist[w]++;
        if (w > best) { best = w; bestc = c; }
    }
    printf("taps [%d,%d], widths searched to %d: max first width %d, e.g. taps",
           lo, hi, cap, best);
    for (int k = lo; k <= hi; k++)
        if ((bestc >> (k - lo)) & 1) printf(" %d", k);
    printf("\n  none found: %ld\n ", hist[0]);
    for (int w = 1; w <= 32; w++)
        if (hist[w]) printf(" %d:%ld", w, hist[w]);
    printf("\n");
}

static void claim(void) {
    uint64_t total = 1ull << (hi - lo + 1);
    long n = 0, bad = 0;
    for (uint64_t c = 1; c < total; c++) {
        n++;
        if (first_width(c) != first_nonzero_fold(c)) bad++;
    }
    printf("taps [%d,%d]: %ld rules, %ld mismatches\n", lo, hi, n, bad);
}

static void lemma(int nmax) {
    for (int N = 1; N <= nmax; N++) {
        uint32_t top = (1u << N) - 1;
        long none = 0;
        for (uint32_t K = 1; K <= top; K++) {
            int found = 0;
            for (uint32_t s = 1; s <= top && !found; s++) found = survives(s, K, N);
            if (!found) none++;
        }
        printf("N=%d: %u nonzero tap sets, %ld without a witness\n", N, top, none);
    }
}

static void sim(int q, int nmax, int ntaps, char **taps) {
    int c[64] = {0};
    for (int j = 0; j < ntaps; j++) c[atoi(taps[j])] = 1;
    int Q = q + 1;
    for (int N = 1; N <= nmax; N++) {
        int bits = N * Q;
        if (bits > 27) { printf("N=%d skipped (%d bits)\n", N, bits); continue; }
        /* s is monotone and registers settle within q ticks of s settling,
           so after (N+1)(q+2) ticks every state is fixed */
        int T = (N + 1) * (q + 2);
        long alive = 0;
        unsigned char st[32][32], nx[32][32];
        for (uint64_t x = 0; x < (1ull << bits); x++) {
            for (int i = 0; i < N; i++)
                for (int b = 0; b < Q; b++) st[i][b] = (x >> (i * Q + b)) & 1;
            for (int t = 0; t < T; t++) {
                for (int i = 0; i < N; i++) {
                    int r = (i + 1) % N, par = c[0] & st[i][0];
                    for (int k = 1; k <= q; k++) par ^= c[k] & st[i][k];
                    nx[i][0] = st[i][0] & par;
                    nx[i][1] = st[r][0];
                    for (int k = 2; k <= q; k++) nx[i][k] = st[r][k - 1];
                }
                memcpy(st, nx, sizeof st);
            }
            int nz = 0;
            for (int i = 0; i < N; i++)
                for (int b = 0; b < Q; b++) nz |= st[i][b];
            alive += nz;
        }
        printf("N=%d: %ld starts never die\n", N, alive);
    }
}

int main(int argc, char **argv) {
    if (argc >= 5 && !strcmp(argv[1], "census")) {
        lo = atoi(argv[2]); hi = atoi(argv[3]); cap = atoi(argv[4]);
        census();
    } else if (argc >= 5 && !strcmp(argv[1], "claim")) {
        lo = atoi(argv[2]); hi = atoi(argv[3]); cap = atoi(argv[4]);
        claim();
    } else if (argc >= 3 && !strcmp(argv[1], "lemma")) {
        lemma(atoi(argv[2]));
    } else if (argc >= 5 && !strcmp(argv[1], "sim")) {
        sim(atoi(argv[2]), atoi(argv[3]), argc - 4, argv + 4);
    } else {
        fprintf(stderr, "usage: census|claim LO HI CAP, lemma NMAX, sim Q NMAX TAPS...\n");
        return 1;
    }
    return 0;
}
