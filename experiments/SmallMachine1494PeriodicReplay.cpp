// Independent return-map check for SmallMachine1494PeriodicCuts.py --audit.
// Input per cycle: id, period and low 20 bits of each row, starting at the minimum.
// Use the raw 1494 rule on low words, never the predecessor strip or its pruning.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
constexpr unsigned limit = 20;

struct Cell {
    unsigned q, out;
};
Cell scan(unsigned x, unsigned h) {
    unsigned q = 0, out = 0;
    for (unsigned k = 0; k < h; ++k) {
        unsigned b = ((x >> k) & 1) ^ (q != 0);
        out |= b << k;
        q = b ? (q + 1) % 3 : 0;
    }
    return {q, out};
}

struct Query {
    string id;
    unsigned d;
    vector<unsigned> states, bits;
};

int main() {
    vector<Query> cuts;
    string id;
    unsigned p;
    while (cin >> id >> p) {
        vector<unsigned> rows(p);
        for (auto &x : rows) if (!(cin >> x)) return 2;
        for (unsigned d = 0; d < limit; ++d) {
            Query cut{id, d, {}, {}};
            for (auto x : rows) {
                auto s = scan(x, d).q;
                cut.states.push_back(s);
                cut.bits.push_back(((x >> d) & 1) ^ (s != 0));
            }
            cuts.push_back(cut);
        }
    }
    uint64_t checked = 0;
    for (unsigned h = 1; h <= limit; ++h) {
        unsigned n = 1u << h;
        vector<Cell> words(n);
        for (unsigned x = 0; x < n; ++x) words[x] = scan(x, h);
        vector<unsigned> next(n), starts;
        vector<unsigned char> mark(n);
        for (const auto &c : cuts) {
            if (c.d >= h) continue;
            starts.clear();
            checked += n;
            for (unsigned x = 0; x < n; ++x) {
                unsigned v = x;
                for (unsigned t = 0; t < c.states.size(); ++t) {
                    auto e = words[v];
                    if (e.q != c.states[t]) { v = n; break; }
                    v = (e.out >> 1) | (c.bits[t] << (h-1));
                }
                next[x] = v;
                if (v < n) starts.push_back(x);
            }
            // Enumerate rings of this partial function. A ring with r
            // vertices has r phase-zero starting words, all reported.
            fill(mark.begin(), mark.end(), 0);
            for (unsigned x : starts) {
                unsigned v = x;
                while (v < n && !mark[v]) { mark[v] = 1; v = next[v]; }
                if (v < n && mark[v] == 1) {
                    unsigned r = 1;
                    for (unsigned w = next[v]; w != v; w = next[w]) ++r;
                    unsigned w = v;
                    do {
                        cout << c.id << ' ' << c.d << ' ' << h << ' ' << w
                             << ' ' << r * c.states.size() << '\n';
                        w = next[w];
                    } while (w != v);
                }
                v = x;
                while (v < n && mark[v] == 1) { mark[v] = 2; v = next[v]; }
            }
        }
    }
    cout << "checked " << checked << '\n';
}
