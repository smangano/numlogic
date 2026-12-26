// Continuations of a 1494 cycle below a cut, for every period at once, one height at a time.
// Input lines: period p, width, then for every phase t the row (bits low first) as a 0/1 string.
// For a cut d the high part is fixed: s(t) is the state entering bit d, b(t) the bit emitted there.
// Vertices (t, v): v = the h bits below the cut; entering state free, leaving state s(t).
// If no directed cycle is left at height h, nothing of any period has h or more bits below the cut.
// Vertices at height h+1 lie over vertices at height h, so the sets stay small enough to go deep.
// At every height the map with entering state A is followed exactly: its cycles are integers.
// Those with more than p ticks are printed as [d, h, period, bits of v at phase 0].
// Usage: fertile H [cap [D [longer|all|audit [first]]]] < cycles.txt
// Cuts first <= d < D. "all" includes same-period alternatives as in explore.py.
// "audit" includes the source itself too, with per-height counts on stderr.
#include <algorithm>
#include <array>
#include <charconv>
#include <climits>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

using Block = unsigned __int128;  // GCC and Clang
using Layers = vector<vector<Block>>;
constexpr int NX[3][2] = {{0,1},{2,0},{0,0}}, OT[3][2] = {{0,1},{1,0},{1,0}};

string hex_block(Block v) {
    string s;
    do {
        s += "0123456789abcdef"[v & 15];
        v >>= 4;
    } while (v);
    reverse(s.begin(), s.end());
    return s;
}

// For each starting block in phase 0, follow the partial map with entering state A.
// All cycles visit phase 0, and each is reported once, even with incoming trees.
void report(const vector<int>& exact, const vector<Block>& starts, int p, int d, int h,
            const string& mode, Block own) {
    vector<int> mark(exact.size(), 0), path;
    for (int k = 0; k < int(starts.size()); ++k) {
        if (mark[k]) continue;
        path.clear();
        int x = k;
        while (x >= 0 && !mark[x]) {
            mark[x] = k + 1;
            path.push_back(x);
            x = exact[x];
        }
        if (x < 0 || mark[x] != k + 1) continue;
        int start = find(path.begin(), path.end(), x) - path.begin();
        int length = int(path.size()) - start;
        while (start % p) ++start;
        Block v = starts[path[start]];
        if (length == p && (mode == "longer" || (mode == "all" && h == d && own == v)))
            continue;
        cout << " [" << d << ',' << h << ',' << length << ',' << hex_block(v) << ']';
    }
}

// Remove sources and sinks recursively. Paths between cycles can remain.
vector<char> prune(const vector<array<int,3>>& edges, const vector<vector<int>>& incoming,
                   vector<int>& degree) {
    int n = int(edges.size());
    vector<int> indegree(n), queue;
    vector<char> live(n, true);
    auto remove_vertex = [&](int k) {
        live[k] = false;
        queue.push_back(k);
    };
    for (int k = 0; k < n; ++k) {
        indegree[k] = int(incoming[k].size());
        if (!degree[k] || !indegree[k]) remove_vertex(k);
    }
    while (!queue.empty()) {
        int k = queue.back();
        queue.pop_back();
        for (int v : edges[k])
            if (v >= 0 && live[v] && --indegree[v] == 0) remove_vertex(v);
        for (int v : incoming[k])
            if (live[v] && --degree[v] == 0) remove_vertex(v);
    }
    return live;
}

int number(const char* arg) {
    int value;
    string s(arg);
    auto end = s.data() + s.size();
    auto result = from_chars(s.data(), end, value);
    return result.ec == errc{} && result.ptr == end ? value : -1;
}

int main(int argc, char** argv) {
    int H = argc > 1 ? number(argv[1]) : -1;
    int cap = argc > 2 ? number(argv[2]) : 400000;
    int D = argc > 3 ? number(argv[3]) : INT_MAX;
    string mode = argc > 4 ? argv[4] : "longer";
    int first = argc > 5 ? number(argv[5]) : 0;
    if (argc > 6 || H < 1 || H > 128 || cap < 1 || first < 0 || D <= first ||
        (mode != "longer" && mode != "all" && mode != "audit")) {
        cerr << "Usage: fertile H [cap [D [longer|all|audit [first]]]], 1 <= H <= 128\n";
        return 2;
    }
    if (mode == "audit") cerr << "cycle,cut,height,candidates,live,status\n";
    int p, W, id = 0;
    while (cin >> p >> W) {
        if (p <= 0 || W <= first) return 2;
        vector<string> rows(p);
        for (auto& row : rows)
            if (!(cin >> row) || int(row.size()) != W || row.find_first_not_of("01") != string::npos)
                return 2;
        cout << "cycle " << ++id << " period " << p << " width " << W << ':';
        string open;
        int closed = 0, max_dead = 0;
        vector<int> state(p, 0), bit(p);
        for (int d = 0; d < min(D, W); ++d) {
            if (d > 0)
                for (int t = 0; t < p; ++t)
                    state[t] = NX[state[t]][rows[t][d-1] - '0'];
            if (d < first) continue;
            for (int t = 0; t < p; ++t) bit[t] = OT[state[t]][rows[t][d] - '0'];
            Block own = 0;
            if (d <= H)
                for (int j = d-1; j >= 0; --j) own = (own << 1) | (rows[0][j] - '0');

            Layers kept(p, vector<Block>(1, 0));
            for (int h = 1; h <= H; ++h) {
                Layers blocks(p);
                vector<size_t> off(p+1, 0);
                for (int t = 0; t < p; ++t) {
                    for (Block v : kept[t]) {
                        blocks[t].push_back(v << 1);
                        blocks[t].push_back(v << 1 | 1);
                    }
                    off[t+1] = off[t] + blocks[t].size();
                }
                if (off[p] > INT_MAX) {
                    cerr << "Graph too large for vertex indices\n";
                    return 2;
                }
                int n = int(off[p]);
                vector<array<int,3>> edges(n, {-1,-1,-1});
                vector<vector<int>> incoming(n);
                vector<int> degree(n, 0), exact(n, -1);
                for (int t = 0; t < p; ++t) {
                    const auto& next = blocks[(t+1) % p];
                    for (size_t i = 0; i < blocks[t].size(); ++i) {
                        int k = int(off[t] + i);
                        for (int q0 = 0; q0 < 3; ++q0) {
                            int q = q0;
                            Block out = 0;
                            for (int j = 0; j < h; ++j) {
                                int x = (blocks[t][i] >> j) & 1;
                                out |= Block(OT[q][x]) << j;
                                q = NX[q][x];
                            }
                            if (q != state[t]) continue;
                            // Drop before inserting the upper bit. Even h=128 fits.
                            Block w = (out >> 1) | (Block(bit[t]) << (h-1));
                            auto it = lower_bound(next.begin(), next.end(), w);
                            if (it == next.end() || *it != w) continue;
                            int m = int(off[(t+1) % p] + (it - next.begin()));
                            if (q0 == 0) exact[k] = m;
                            auto& row = edges[k];
                            if (find(row.begin(), row.end(), m) == row.end()) {
                                row[degree[k]++] = m;
                                incoming[m].push_back(k);
                            }
                        }
                    }
                }
                report(exact, blocks[0], p, d, h, mode, own);
                auto live = prune(edges, incoming, degree);
                int alive = 0;
                for (int t = 0; t < p; ++t) {
                    kept[t].clear();
                    for (size_t i = 0; i < blocks[t].size(); ++i)
                        if (live[off[t]+i]) kept[t].push_back(blocks[t][i]);
                    alive += int(kept[t].size());
                }
                if (mode == "audit")
                    cerr << id << ',' << d << ',' << h << ',' << n << ',' << alive << ','
                         << (!alive ? "dead" : alive > cap ? "cap" : h == H ? "limit" : "live") << '\n';
                if (!alive) {
                    ++closed;
                    max_dead = max(max_dead, h);
                    break;
                }
                if (alive > cap || h == H) {
                    open += " " + to_string(d) + "(" +
                            (alive > cap ? "cap at " + to_string(h) : to_string(alive)) + ")";
                    break;
                }
            }
        }
        cout << " closed cuts " << closed << ", largest height needed " << max_dead
             << " | still open:" << (open.empty() ? " none" : open) << endl;
    }
    return id && cin.eof() ? 0 : 2;
}
