// Re-entry events of Collatz orbits that avoid 5 mod 8.
//
// Every odd n = 3 mod 4 is n = 2^j q - 1 with q odd, j >= 2.  Put u = j - 1.
// One event:
//   t = 3^u q - 1,  e = v2(t).      e odd  -> the orbit visits 5 mod 8 (HIT).
//   e even: b = e/2, w = t / 2^e,   n' = 2*3^b*w + 1  (again 3 mod 4),
//           u' = v2(3^b w + 1) is the re-entry depth.
// Between n and n' the odd iterates are 7 mod 8 (u-1 times), 3 mod 8 (once),
// 1 mod 8 (b times); none is 5 mod 8.  n'/n ~ (3/2)^u (3/4)^b.
//
// usage: reentry58 first_chunk n_chunks outdir [log2_chunk=32]
// chunk c covers seeds n = 3 mod 4 in [c*2^L, (c+1)*2^L).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
typedef unsigned __int128 u128;
typedef uint64_t u64;

static u128 P3[81];
static int BL3[81];
static inline int ctz128(u128 x) {
    u64 lo = (u64)x;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((u64)(x >> 64));
}
static inline int bitlen(u128 x) {
    u64 hi = (u64)(x >> 64);
    if (hi) return 128 - __builtin_clzll(hi);
    u64 lo = (u64)x;
    return lo ? 64 - __builtin_clzll(lo) : 0;
}

enum { KMAX = 96, UMAX = 64, EMAX = 96, BMAX = 48 };
struct Stats {
    u64 cntK[KMAX], firstK[KMAX];            // chain length (successful events before the hit)
    u64 cntTH[KMAX], firstTH[KMAX];          // resolved by hit before ever dropping below seed, after tau-1 events
    u64 cntTD[KMAX], firstTD[KMAX];          // resolved by dropping below seed after tau events
    u64 E1[UMAX][EMAX], E2[UMAX][EMAX];      // (u, e) of first / later events (e odd = hit)
    u64 BU[BMAX][UMAX];                      // (b of a successful event, re-entry depth u')
    u64 overflow, seeds;
    int maxbits; u64 maxbits_seed;
    int maxgain; u64 maxgain_seed;           // bitlen(peak) - bitlen(seed)
};

static void run_chunk(u64 c, int L, const char* outdir) {
    static Stats S; memset(&S, 0, sizeof S);
    u64 lo = c << L, hi = (c + 1) << L;
    for (u64 n0 = lo + 3; n0 < hi; n0 += 4) {
        u128 n = n0;
        int K = 0, bl0 = bitlen(n), dropped = 0;
        S.seeds++;
        for (;;) {
            u128 np1 = n + 1;
            int j = ctz128(np1), u = j - 1;
            u128 q = np1 >> j;
            if (u > 80 || bitlen(q) + BL3[u] > 125) { S.overflow++; break; }
            u128 t = P3[u] * q - 1;
            int e = ctz128(t);
            int uu = u < UMAX ? u : UMAX - 1, ee = e < EMAX ? e : EMAX - 1;
            if (K == 0) S.E1[uu][ee]++; else S.E2[uu][ee]++;
            if (e & 1) {                       // visits 5 mod 8
                if (!dropped) { S.cntTH[K + 1]++; if (!S.firstTH[K + 1]) S.firstTH[K + 1] = n0; }
                break;
            }
            int b = e >> 1;
            u128 w = t >> e;
            if (b > 80 || bitlen(w) + BL3[b] > 125) { S.overflow++; break; }
            u128 x = P3[b] * w + 1;
            n = 2 * x - 1;
            K++;
            int up = ctz128(x);
            S.BU[b < BMAX ? b : BMAX - 1][up < UMAX ? up : UMAX - 1]++;
            int bl = bitlen(n);
            if (bl > S.maxbits) { S.maxbits = bl; S.maxbits_seed = n0; }
            if (bl - bl0 > S.maxgain) { S.maxgain = bl - bl0; S.maxgain_seed = n0; }
            if (!dropped && n < (u128)n0) {
                dropped = 1; S.cntTD[K]++; if (!S.firstTD[K]) S.firstTD[K] = n0;
            }
            if (K >= KMAX - 2) { S.overflow++; break; }
        }
        S.cntK[K]++; if (!S.firstK[K]) S.firstK[K] = n0;
    }
    std::string tmp = std::string(outdir) + "/tmp-" + std::to_string(c);
    std::string fin = std::string(outdir) + "/chunk-" + std::to_string(c) + ".txt";
    FILE* f = fopen(tmp.c_str(), "w");
    if (!f) { perror("open"); exit(1); }
    fprintf(f, "C %llu %d seeds %llu overflow %llu maxbits %d %llu maxgain %d %llu\n", (unsigned long long)c, L,
            (unsigned long long)S.seeds, (unsigned long long)S.overflow, S.maxbits, (unsigned long long)S.maxbits_seed,
            S.maxgain, (unsigned long long)S.maxgain_seed);
    for (int k = 0; k < KMAX; k++) if (S.cntK[k]) fprintf(f, "K %d %llu %llu\n", k, (unsigned long long)S.cntK[k], (unsigned long long)S.firstK[k]);
    for (int k = 0; k < KMAX; k++) if (S.cntTH[k]) fprintf(f, "TH %d %llu %llu\n", k, (unsigned long long)S.cntTH[k], (unsigned long long)S.firstTH[k]);
    for (int k = 0; k < KMAX; k++) if (S.cntTD[k]) fprintf(f, "TD %d %llu %llu\n", k, (unsigned long long)S.cntTD[k], (unsigned long long)S.firstTD[k]);
    for (int u = 0; u < UMAX; u++) for (int e = 0; e < EMAX; e++) {
        if (S.E1[u][e]) fprintf(f, "E1 %d %d %llu\n", u, e, (unsigned long long)S.E1[u][e]);
        if (S.E2[u][e]) fprintf(f, "E2 %d %d %llu\n", u, e, (unsigned long long)S.E2[u][e]);
    }
    for (int b = 0; b < BMAX; b++) for (int u = 0; u < UMAX; u++)
        if (S.BU[b][u]) fprintf(f, "BU %d %d %llu\n", b, u, (unsigned long long)S.BU[b][u]);
    fclose(f);
    rename(tmp.c_str(), fin.c_str());
}

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s first_chunk n_chunks outdir [log2_chunk]\n", argv[0]); return 2; }
    u64 c0 = strtoull(argv[1], 0, 10), nc = strtoull(argv[2], 0, 10);
    int L = argc > 4 ? atoi(argv[4]) : 32;
    P3[0] = 1; for (int i = 1; i <= 80; i++) P3[i] = P3[i - 1] * 3;
    for (int i = 0; i <= 80; i++) BL3[i] = bitlen(P3[i]);
    for (u64 c = c0; c < c0 + nc; c++) run_chunk(c, L, argv[3]);
    return 0;
}
