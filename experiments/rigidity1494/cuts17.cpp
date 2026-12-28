// Reuse the coloring helper's clique search when traversing the record tree.
// Only produces hints. Lean checks each witness against the depth-16 filter.
#define RIGIDITY_CUT_LIBRARY
#include "derive_cuts.cpp"

extern "C" int cuts17(const unsigned *table, const char *w, int n, int *cuts) {
    if (n >= 127) return -1;
    if (n < 15) return 0;
    Graph g(n+1);
    auto follow = [&](unsigned q, int start, int end) {
        for (int t = start; t < end && q != 18; ++t)
            q = table[q*4+w[t]-'0'];
        return q;
    };
    unsigned q[128] = {};
    for (int i = 0; i < n; ++i) q[i+1] = follow(q[i], i, i+1);
    for (int i = 0; i < n; ++i) {
        for (int j = i+1; j <= n; ++j) {
            if (follow(q[i], j, n) == 18 || follow(q[j], i, n) == 18)
                g.forbid(i,j);
        }
    }
    Witness ans;
    if (!clique(g, g.active, 16, ans)) return 0;
    copy_n(ans.begin(), 16, cuts);
    return 1;
}
