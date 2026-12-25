/* Exact sums over tops for machine 1494.
   For every word of T moves (chronological, G = growth tick, S = shrink tick) the number of
   D-bit tops (leading bit 1) that spell it, counted as a sum of 2^(D-K) over the minimal deciding
   prefixes of length K <= D.  A top "spells" a word when its bits alone decide the last T moves
   of every orbit that arrives at a row with that top (note 7.1).
   usage: gcc -O3 -o topsum topsum.c && ./topsum T D out.bin      (T = 8, D = 40: 25 s)
   writes 2^T uint64 counts, then the count of undecided D-bit tops
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int T, D;
static uint64_t *cnt, undecided = 0, nodes = 0, leaves = 0;
static unsigned char bits[80];

/* number of moves decided by bits[0..K-1]; moves[i] = 1 for G, most recent first */
static int back_moves(int K, unsigned char *moves, int want) {
    unsigned char cur[84], img[84];
    int len = K, n = 0;
    memcpy(cur, bits, K);
    while (len > 0 && n < want) {
        int L = 0;
        while (L < len && cur[L]) L++;
        if (L == len) break;
        int z = len - 1;
        while (cur[z]) z--;
        int r = 0;
        for (int d = z - 1; d >= 0; d--) {
            img[d] = cur[d] ^ (r % 3 != 0);
            r = cur[d] ? r + 1 : 0;
        }
        if (L % 3) {            /* shrink tick: parent is two wider, one new cell on top */
            cur[0] = 1;
            memcpy(cur + 1, img, z);
            len = z + 1;
            moves[n++] = 0;
        } else {                /* growth tick: parent is one narrower */
            memcpy(cur, img + 2, z - 2);
            len = z - 2;
            moves[n++] = 1;
        }
    }
    return n;
}

static void dfs(int K) {
    unsigned char mv[64];
    nodes++;
    int n = back_moves(K, mv, T);
    if (n >= T) {
        unsigned code = 0;
        for (int i = T - 1; i >= 0; i--) code = code * 2 + mv[i];
        cnt[code] += 1ULL << (D - K);
        leaves++;
        return;
    }
    if (K == D) { undecided++; return; }
    bits[K] = 0; dfs(K + 1);
    bits[K] = 1; dfs(K + 1);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: topsum T D out.bin\n"); return 1; }
    T = atoi(argv[1]); D = atoi(argv[2]);
    if (T > 24 || D > 62) { fprintf(stderr, "T <= 24, D <= 62\n"); return 1; }
    cnt = calloc((size_t)1 << T, sizeof(uint64_t));
    bits[0] = 1;
    dfs(1);
    FILE *f = fopen(argv[3], "wb");
    fwrite(cnt, sizeof(uint64_t), (size_t)1 << T, f);
    fwrite(&undecided, sizeof(uint64_t), 1, f);
    fclose(f);
    fprintf(stderr, "T=%d D=%d nodes=%llu leaves=%llu undecided=%llu (share %.3e)\n", T, D,
            (unsigned long long)nodes, (unsigned long long)leaves, (unsigned long long)undecided,
            (double)undecided / (double)(1ULL << (D - 1)));
    return 0;
}
