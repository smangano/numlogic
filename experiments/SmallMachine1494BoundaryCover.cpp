// Inductive-invariant synthesis on k-bit projections of moving columns.
// C++17. Input: period p, then p pairs (low k bits of upper integer, state).
// See notes/1494-boundary-invariant.md. No maximum period in the SCC test.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;

namespace {
struct Vertex {
    int key; // phase * 2^k + block
    array<int,6> dest; // two possible next top bits for each entering state
    explicit Vertex(int x): key(x), dest{-1,-1,-1,-1,-1,-1} {}
};
constexpr int cap = 6500000;
struct Cover {
    int p, k, m;
    vector<int> index;
    vector<Vertex> g;
    size_t edges = 0;

    Cover(int period, int width): p(period), k(width), m(1<<width), index(p*m,-1) {}

    int intern(int key) {
        if (index.at(key)<0) {
            if (g.size()>=cap) throw runtime_error("vertex limit; inconclusive");
            index[key]=int(g.size());
            g.emplace_back(key);
        }
        return index[key];
    }

    void insert(int x, int q, int y) {
        int i=intern(x), j=intern(y);
        int& d=g[i].dest[2*q+((y>>(k-1))&1)];
        if (d<0) { d=j; ++edges; }
        else if (d!=j) throw runtime_error("inconsistent destination");
    }

    // Lift a base edge to a new low bit. The visible output e of the old
    // column is exactly the new low bit of the next vertex. The target
    // old state must be next(r,b), where r is the new entering state.
    static int lift(const vector<Vertex>& base, int v, int slot) {
        int r=slot/2, b=v&1;
        int q=(b^(r!=0)) ? (r+1)%3 : 0;
        const auto& u=base[v/2];
        int w=u.dest[2*q+(slot&1)];
        if (w<0) return -1;
        return 2*w+((u.key&1)^(q!=0));
    }

    // Iterative Tarjan. Either all lifted edges, or only A in the base.
    vector<int> components(bool lifted) const {
        int n=int(g.size())*(lifted?2:1), degree=lifted?6:2;
        vector<int> order(n,-1), low(n), root(n,-1), active, dfs;
        vector<unsigned char> cursor(n);
        int count=0;
        auto enter=[&](int v) {
            active.push_back(v); dfs.push_back(v);
            low[v]=order[v]=count++;
        };
        for (int start=0;start<n;++start) if (order[start]<0) {
            enter(start);
            while (!dfs.empty()) {
                int v=dfs.back();
                if (cursor[v]<degree) {
                    int j=cursor[v]++;
                    int w=lifted ? lift(g,v,j) : g[v].dest[j];
                    if (w<0) continue;
                    if (order[w]<0) enter(w);
                    else if (root[w]<0) low[v]=min(low[v],order[w]);
                } else {
                    if (low[v]==order[v]) {
                        int w;
                        do {
                            w=active.back(); active.pop_back();
                            root[w]=v;
                        } while (w!=v);
                    }
                    dfs.pop_back();
                    if (!dfs.empty()) low[dfs.back()]=min(low[dfs.back()],low[v]);
                }
            }
        }
        return root;
    }

    int project(const vector<Vertex>& base, int v) const {
        int x=base[v/2].key;
        return (x/m)*m + ((x*2+(v&1))&(m-1));
    }

    void step(bool separate) {
        const auto root=components(true);
        // Snapshot the source edges. Insertion must never affect this lift.
        auto old=g;
        if (separate) {
            for (const auto& u:old) index[u.key]=-1;
            g.clear(); edges=0;
        }
        for (int v=0;v<int(root.size());++v) {
            int x=project(old,v);
            for (int slot=0;slot<6;++slot) {
                int w=lift(old,v,slot);
                if (w>=0 && root[v]==root[w]) insert(x,slot/2,project(old,w));
            }
        }
    }

    // Return a closed A walk through the chosen edge. Keep the vertex
    // path for an independent replay of the entire proposed witness.
    vector<int> loop(int v, int w, const vector<int>& root) const {
        vector<int> back(g.size(),-1), queue={w};
        back[w]=w;
        for (size_t i=0;i<queue.size() && back[v]<0;++i) {
            int y=queue[i];
            for (int r=0;r<2;++r) {
                int z=g[y].dest[r];
                if (z>=0 && root[z]==root[v] && back[z]<0) {
                    queue.push_back(z); back[z]=y;
                }
            }
        }
        if (back[v]<0) throw runtime_error("missing return path");
        vector<int> a;
        for (int i=v;i!=w;i=back[i]) a.push_back(back[i]);
        a.push_back(v);
        reverse(a.begin(),a.end());
        return a;
    }

    string report(vector<int> a) const {
        auto phase0=find_if(a.begin(),a.end(),[&](int v){return g[v].key<m;});
        if (phase0==a.end()) throw runtime_error("no phase zero");
        rotate(a.begin(),phase0,a.end());
        string bits;
        for (size_t i=0;i<a.size();++i) {
            int u=a[i], v=a[(i+1)%a.size()];
            if (g[u].key/m!=int(i%p) || (g[u].dest[0]!=v && g[u].dest[1]!=v))
                throw runtime_error("bad A walk");
            bits+=char('0'+(g[u].key&1));
        }
        for (size_t i=0;i<bits.size();++i)
            if (bits[i]!=bits[(i+48)%bits.size()]) return bits;
        throw runtime_error("no discrepancy in witness");
    }

    string unsafe() const {
        auto root=components(false);
        vector<int> count(g.size());
        for (int r:root) ++count[r];
        for (int i=0;i<int(g.size());++i) if (count[root[i]]>1) {
            int a=g[i].dest[0], b=g[i].dest[1];
            if (a>=0 && b>=0 && root[a]==root[i] && root[b]==root[i]) {
                vector<int> walk;
                for (int w:{a,b}) {
                    auto l=loop(i,w,root);
                    for (int j=0;j<2;++j) walk.insert(walk.end(),l.begin(),l.end());
                }
                return report(walk);
            }
        }
        // Now every nontrivial SCC is a simple circuit. The vertex is
        // determined by phase and the next k parity bits.
        for (int i=0;i<int(g.size());++i) if (48%count[root[i]]) {
            for (int j=0;j<2;++j) {
                int w=g[i].dest[j];
                if (w>=0 && root[w]==root[i]) return report(loop(i,w,root));
            }
        }
        return {};
    }
};
}

int main(int argc,char** argv) {
    try {
        bool separate=argc==4 && string(argv[3])=="--separate";
        if (argc!=3 && !separate) throw runtime_error("arguments: width rounds [--separate]");
        int k=stoi(argv[1]), rounds=stoi(argv[2]),p;
        if (k<1 || k>22 || rounds<0 || !(cin>>p) || (p!=24 && p!=48))
            throw runtime_error("bad parameters");
        Cover g(p,k);
        vector<int> x(p),q(p);
        for (int i=0;i<p;++i) {
            if (!(cin>>x[i]>>q[i]) || x[i]<0 || x[i]>=g.m || q[i]<0 || q[i]>=3)
                throw runtime_error("bad boundary");
            x[i]+=i*g.m;
        }
        for (int i=0;i<p;++i) {
            // A valid edge determines all but the top bit of the next block.
            int state=q[i], y=0;
            for (int j=0;j<k;++j) {
                int e=((x[i]>>j)&1)^(state!=0);
                y|=e<<j;
                state=e ? (state+1)%3 : 0;
            }
            int next=x[(i+1)%p];
            if ((y>>1)!=(next%(g.m/2))) throw runtime_error("invalid overlap");
            g.insert(x[i],q[i],next);
        }
        size_t old=0;
        for (int h=0;h<=rounds;++h) {
            cout << h << ' ' << g.g.size() << ' ' << g.edges << endl;
            auto bad=g.unsafe();
            if (!bad.empty()) { cout << "splice " << bad << endl; return 0; }
            if (separate && !g.edges) { cout << "empty" << endl; return 0; }
            if (!separate && old==g.edges) { cout << "invariant" << endl; return 0; }
            if (h==rounds) break;
            old=g.edges;
            g.step(separate);
        }
        cout << "round limit; inconclusive" << endl;
        return 2;
    } catch (const exception& e) {
        cerr << e.what() << endl;
        return 2;
    }
}
