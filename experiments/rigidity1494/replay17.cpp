// Arithmetic replay of the ordinary cut graph. Driver: replay17.py.
// Input: two successors for every row 0..131071 from free_bit.scan.
// No minimized filter, SAT program or previous list is read.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
constexpr int depth = 16, rows = 1 << depth;
int cap;
// One departure, depth deadlines of at most 22 ticks, and cut 0.
constexpr int limit = 2 + 22 * depth;
using Low = uint16_t;
using Set = vector<Low>;
array<int, 2> succ[2 * rows];
vector<Low> arc[4][rows];

// Raw low endings, sorted and interned. The empty set has ID 0.
struct Hash {
    size_t operator()(const Set &s) const {
        size_t x = s.size();
        for (auto t : s) x = (x ^ t) * 1099511628211ull;
        return x;
    }
};
unordered_map<Set, int, Hash> ids;
// Node addresses in unordered_map remain valid across rehashes.
vector<const Set *> labels;
vector<array<int, 4>> moves;
int intern(Set s) {
    auto result = ids.emplace(std::move(s), int(ids.size()));
    if (result.second) {
        labels.push_back(&result.first->first);
        moves.push_back({-1, -1, -1, -1});
    }
    return result.first->second;
}

int advance_id(int id, int a) {
    int dest = moves[id][a];
    if (dest < 0) {
        Set out;
        for (Low s : *labels[id])
            for (Low t : arc[a][s]) out.push_back(t);
        sort(out.begin(), out.end());
        out.erase(unique(out.begin(), out.end()), out.end());
        dest = intern(std::move(out));
        moves[id][a] = dest;
    }
    return dest;
}

// Greedy independent sets bound the possible clique size at every
// position of the resulting order. Try to build a clique backwards.
struct Mask {
    static constexpr int limbs = (limit + 63) / 64;
    uint64_t w[limbs]{};
    void set(int i) { w[i/64] |= uint64_t(1) << (i%64); }
    void reset(int i) { w[i/64] &= ~(uint64_t(1) << (i%64)); }
    int first() const {
        for (int i = 0; i < limbs; i++)
            if (w[i]) return 64*i + __builtin_ctzll(w[i]);
        return -1;
    }
    void subtract(const Mask &a) {
        for (int i = 0; i < limbs; i++) w[i] &= ~a.w[i];
    }
    Mask intersect(const Mask &a) const {
        Mask out;
        for (int i = 0; i < limbs; i++) out.w[i] = w[i] & a.w[i];
        return out;
    }
};
bool clique(const Mask *adj, Mask pool, int need) {
    if (need == 1) return pool.first() >= 0;
    int next = 0, groups = 0;
    int order[limit], color[limit];
    for (Mask rest = pool; rest.first() >= 0; ) {
        ++groups;
        for (Mask batch = rest; batch.first() >= 0; ) {
            int u = batch.first();
            order[next] = u;
            color[next++] = groups;
            rest.reset(u);
            batch.reset(u);
            batch.subtract(adj[u]);
        }
    }
    while (next) {
        if (color[--next] < need) return false;
        int u = order[next];
        pool.reset(u);
        if (clique(adj, pool.intersect(adj[u]), need - 1)) return true;
    }
    return false;
}

struct Frame {
    vector<int> cut;
    array<int, limit> prefix;
};
Frame frames[limit];
string word;
int gap;
long nodes = 1, complete = 0, found = 0;

// Cut (i,j) carries the full set of possible endings of the prefix
// of length i followed by the suffix from j. The diagonal is the
// actual word. For each new label, update older cuts, then add the
// final cut by following the matching suffix from the new ending.
void visit(int row, int target, int clock) {
    int n = int(word.size());
    assert(n < limit);
    Frame &p = frames[n];
    if (++nodes % 100000 == 0)
        cerr << nodes << " nodes, " << found << " candidates, " << ids.size() << " sets\n";
    bool done = target > rows;
    if (done) ++complete;
    if (!done && clock == 0) return;
    // If either splice has no ending, the two cuts must differ.
    // This conflict persists under any further common continuation.
    int stride = n + 1, edges = 0;
    Mask adj[limit] = {};
    for (int i = 0; i <= n; ++i) {
        for (int j = 0; j < i; ++j) {
            if (!p.cut[i*stride+j] || !p.cut[j*stride+i]) {
                adj[i].set(j);
                adj[j].set(i);
                ++edges;
            }
        }
    }
    Mask all;
    for (int i = 0; i <= n; ++i) all.set(i);
    if (clique(adj, all, cap)) return;
    if (done) {
        int m = cap - 1;
        while (!clique(adj, all, m)) --m;
        ++found;
        cout << word << '\t' << edges << '\t' << m << endl;
        return;
    }
    assert(n + 1 < limit);
    // Later visits to zero are ordinary steps. Only first crossings of
    // successive powers of two reset the clock, including on the last tick.
    for (int b = 0; b < 2; ++b) {
        int y = succ[row][b], a = 2*(row & 1) + b;
        int dest = advance_id(p.prefix[n], a);
        if (!dest) continue;
        Frame &q = frames[n+1];
        word.push_back(char('0'+a));
        q.prefix = p.prefix;
        q.prefix[n+1] = dest;
        q.cut.resize((stride+1)*(stride+1));
        for (int i = 0; i <= n; ++i) {
            for (int j = 0; j <= n; ++j)
                q.cut[i*(stride+1)+j] = advance_id(p.cut[i*stride+j], a);
            q.cut[i*(stride+1)+stride] = p.prefix[i];
            int back = dest;
            for (int h = i; h <= n && back; ++h)
                back = advance_id(back, word[h]-'0');
            q.cut[stride*(stride+1)+i] = back;
        }
        q.cut.back() = dest;
        assert(y < 2*target);
        visit(y, y >= target ? 2*target : target, y >= target ? gap : clock-1);
        word.pop_back();
    }
}

int main(int argc, char **argv) {
    gap = argc == 2 ? atoi(argv[1]) : 22;
    assert(gap == 22 || gap == 20);
    cap = gap == 22 ? 16 : 15;
    for (auto &s : succ) if (!(cin >> s[0] >> s[1])) return 2;
    // For each parity p the two possible projected successors differ.
    // Tag every lifted edge by the unique branch it realizes at p.
    for (int p = 0; p < 2; ++p) {
        assert(succ[p][0] != succ[p][1]);
        for (int s = 0; s < rows; ++s)
            for (int y : succ[p*rows+s]) {
                int b = (y / rows == succ[p][1]);
                assert(y / rows == succ[p][b]);
                arc[2*p+b][s].push_back(y % rows);
            }
    }
    Set start(rows);
    iota(start.begin(), start.end(), 0);
    intern({});
    int source = intern(std::move(start)), dest = advance_id(source, 1);
    assert(succ[0][0] == 0 && succ[0][1] == 1);
    // Skip only initial waits at zero. For the word "1", the four
    // splice words are "1", "", "11" and "1" in row-major order.
    frames[1].prefix[0] = source;
    frames[1].prefix[1] = dest;
    frames[1].cut = {dest, source, advance_id(dest, 1), dest};
    word = "1";
    visit(1, 2, gap);
    cerr << nodes << " nodes, " << complete << " complete, " << found << " candidates\n";
}
