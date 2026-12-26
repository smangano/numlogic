// Diagnostic copy of experiments/SmallMachine1494BoundaryCheck.cpp (Codex, PR 100).
// Added: the DIAG lines, which test U^j(word) against layer 96-j.
// Build: g++ -O3 -std=c++17 hist.cpp -o hist   (about 12 s, no input)

// Independent replay of the exact-height obstruction for B, k = 20.
// Build with c++ -O3 -std=c++17. No arguments, input data or dependencies.
// The only data are the B codes from SmallMachine1494BoundaryWitness.lean
// and the proposed bad A word. No counts or SCCs are taken on trust.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using std::vector;
using Byte = std::uint8_t;
constexpr int k = 20, size = 1 << k, period = 24, height = 96;
constexpr int B[] = {2,1,2,5,1,3,1,0,0,0,0,1,2,1,2,0,1,3,1,0,0,0,0,1};
const std::string candidate =
    "100010100001010100100100001100111111100101111100011001001101110010110101";

// [entering state][input] -> (next state, emission), A=0, B=1, C=2.
struct Cell { int next, out; };
constexpr Cell table[3][2] = {
    {{0,0},{1,1}}, {{2,1},{0,0}}, {{0,1},{0,0}}
};

void check(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}

// Independently scan a 21-bit strip. The low k bits of the next strip
// are the scan result with the lowest emission discarded.
int scan(int q, int x) {
    int y = 0;
    for (int i=0; i<=k; ++i) {
        Cell c = table[q][(x>>i)&1];
        y |= c.out << i;
        q = c.next;
    }
    return y >> 1;
}

// Decode a temporal column into low k-bit input blocks. Each next column's
// emission at t is the current column's input at t+1. Wrap at the seam.
vector<int> blocks(vector<int> code) {
    int n = int(code.size());
    vector<int> x(n), input(n);
    for (int j=0; j<k; ++j) {
        for (int t=0; t<n; ++t) {
            int q = code[t]/2;
            input[t] = table[q][0].out == code[t]%2 ? 0 : 1;
            x[t] |= input[t] << j;
        }
        for (int t=0; t<n; ++t)
            code[t] = 2*table[code[t]/2][input[t]].next + input[(t+1)%n];
    }
    return x;
}

// Key = (phase, k-bit input). An observation adds the entering state
// and the high bit of the next input. The scanner forces the other bits.
struct Layer {
    vector<Byte> masks = vector<Byte>(period*size);
    vector<int> keys;
    int edges = 0;

    void allow(int key, int q, int top) {
        Byte bit = Byte(1 << (2*q+top));
        if (masks[key] & bit) return;
        if (!masks[key]) keys.push_back(key);
        masks[key] |= bit;
        ++edges;
    }

    bool contains(const vector<int>& code) const {
        auto x = blocks(code);
        for (int t=0; t<int(code.size()); ++t) {
            int y = x[(t+1)%code.size()], q = code[t]/2;
            if (scan(q,x[t])%(size/2) != y%(size/2)) return false;
            int slot = 2*q + y/(size/2);
            if (!(masks[(t%period)*size+x[t]] & (1<<slot))) return false;
        }
        return true;
    }
};

Layer seed() {
    vector<int> code(B, B+period);
    auto x = blocks(code);
    Layer l;
    for (int t=0; t<period; ++t)
        l.allow(t*size+x[t], B[t]/2, x[(t+1)%period]/(size/2));
    check(l.contains(code), "inconsistent seed");
    return l;
}

// Explicit graph of 21-bit inputs. Slots 2*q and 2*q+1 differ in the
// extra bit supplied to the next strip above the scanner's 20 outputs.
using Row = std::array<int,6>;
vector<int> kosaraju(const vector<Row>& g) {
    int n = int(g.size());
    vector<int> end(n+1);
    for (const Row& row : g)
        for (int w : row) if (w>=0) ++end[w];
    for (int i=1; i<=n; ++i) end[i] += end[i-1];
    vector<int> reverse(end[n]);
    for (int v=0; v<n; ++v)
        for (int w : g[v]) if (w>=0) reverse[--end[w]] = v;
    // The decremented counts are now starts of incoming adjacency lists.
    vector<Byte> seen(n), cursor(n);
    vector<int> stack, order;
    order.reserve(n);
    for (int s=0; s<n; ++s) {
        if (seen[s]) continue;
        stack.push_back(s);
        seen[s] = 1;
        while (!stack.empty()) {
            int v = stack.back();
            if (cursor[v]==6) {
                stack.pop_back();
                order.push_back(v);
            } else {
                int w = g[v][cursor[v]++];
                if (w>=0 && !seen[w]) {
                    seen[w] = 1;
                    stack.push_back(w);
                }
            }
        }
    }
    vector<int> comp(n,-1);
    for (auto it=order.rbegin(); it!=order.rend(); ++it) {
        int s = *it;
        if (comp[s]>=0) continue;
        stack.push_back(s);
        comp[s] = s;
        while (!stack.empty()) {
            int v = stack.back();
            stack.pop_back();
            for (int i=end[v]; i<end[v+1]; ++i) {
                int w = reverse[i];
                if (comp[w]<0) {
                    comp[w] = s;
                    stack.push_back(w);
                }
            }
        }
    }
    return comp;
}

Layer predecessor(const Layer& l, const vector<int>& id) {
    vector<Row> g(2*l.keys.size());
    for (int v=0; v<int(g.size()); ++v) {
        int key = l.keys[v/2], phase = key/size;
        int x = 2*(key%size) + v%2;
        g[v].fill(-1);
        for (int q=0; q<3; ++q) {
            int upper = table[q][x&1].next;
            int mask = (l.masks[key] >> (2*upper)) & 3;
            if (!mask) continue;
            int low = scan(q,x);
            for (int extra=0; extra<2; ++extra) if (mask & (1<<extra)) {
                int y = low + size*extra;
                int dst = id[((phase+1)%period)*size+y/2];
                check(dst>=0, "strip goes outside upper layer");
                g[v][2*q+extra] = 2*dst+(y&1);
            }
        }
    }
    auto comp = kosaraju(g);
    Layer next;
    for (int v=0; v<int(g.size()); ++v) {
        int key = l.keys[v/2];
        int projected = (key/size)*size + (2*key+v%2)%size;
        for (int slot=0; slot<6; ++slot) {
            int w = g[v][slot];
            if (w<0 || comp[v]!=comp[w]) continue;
            // An edge in an SCC lies on a cyclic word. Project the
            // corresponding strip down to its low k bits only now.
            int top = (l.keys[w/2] >> (k-2)) & 1;
            next.allow(projected,slot/2,top);
        }
    }
    return next;
}
} // namespace

int main() {
    try {
        check(candidate.size()==72, "wrong length");
        for (int i=1; i<72; ++i)
            check(candidate != candidate.substr(i)+candidate.substr(0,i), "shorter period");
        vector<int> code;
        for (char c : candidate) {
            check(c=='0' || c=='1', "nonbinary candidate");
            code.push_back(c-'0'); // state A, emission equal to input
        }
        auto l = seed();
        vector<int> id(period*size,-1);
        for (int h=0; h<=height; ++h) {
            std::cout << h << ' ' << l.keys.size() << ' ' << l.edges << std::endl;
            {   // DIAGNOSTIC: does U^(96-h) of the word pass layer h?
                auto c=code; int n=c.size();
                for(int j=0;j<height-h;++j){ vector<int> in(n);
                    for(int t=0;t<n;++t) in[t]=table[c[t]/2][0].out==c[t]%2?0:1;
                    vector<int> d(n);
                    for(int t=0;t<n;++t) d[t]=2*table[c[t]/2][in[t]].next+in[(t+1)%n];
                    c=d; }
                auto x=blocks(c); int ok=0;
                for(int t=0;t<n;++t){ int y=x[(t+1)%n],q=c[t]/2;
                    if(l.masks[(t%period)*size+x[t]]&(1<<(2*q+y/(size/2)))) ++ok; }
                std::cout<<"DIAG level_above "<<height-h<<" layer "<<h<<" ticks_ok "<<ok<<"/72\n"; }
            if (h==height) break;
            for (int i=0; i<int(l.keys.size()); ++i) id[l.keys[i]] = i;
            auto next = predecessor(l,id);
            for (int key : l.keys) id[key] = -1;
            l = std::move(next);
        }
        std::cout << "verified A word of least period 72 in exact layer 96\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
