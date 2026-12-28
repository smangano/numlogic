// c++ -std=c++17 -O3 -Wall -Wextra -Werror SmallMachine11286Ceilings.cpp -o /tmp/ceilings
// For K=0,1,2 recognize all words whose first n observations have D <= K.
// Words are low first. All high zero padding is ignored. A vertex accepts
// iff input ending at that vertex (with an implicit zero tail) passes.
#ifdef NDEBUG
#error Run this verifier with assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

struct State { unsigned to[2]; bool accept; };
using Dfa = vector<State>;

// Moore refinement. Since appending 0 preserves acceptance, the pair of
// successor colors refines the previous partition even in the first pass.
// At the end check the quotient map on EVERY vertex and transition.
Dfa minimize(const Dfa& g) {
    unsigned n=g.size(), m=2;
    vector<unsigned> label(n), next(n), links(n), heads(n), tags(n);
    for (unsigned i=0; i<n; ++i) {
        label[i]=g[i].accept;
        assert(g[i].accept==g[g[i].to[0]].accept);
    }
    for (;;) {
        // Bucket by the color on 0, then index by the color on 1.
        fill(heads.begin(),heads.begin()+m,n);
        for (unsigned u=n; u-->0;) {
            unsigned a=label[g[u].to[0]];
            links[u]=heads[a];
            heads[a]=u;
        }
        unsigned k=0;
        vector<unsigned> idx(m);
        fill(tags.begin(),tags.begin()+m,n);
        for (unsigned a=0; a<m; a++) {
            for (unsigned u=heads[a]; u!=n; u=links[u]) {
                unsigned b=label[g[u].to[1]];
                if (tags[b]!=a) { tags[b]=a; idx[b]=k++; }
                next[u]=idx[b];
            }
        }
        label.swap(next);
        assert(k>=m);
        if (k==m) break;
        m=k;
    }
    unsigned first=label[0];
    for (auto& i:label) i=(i+m-first)%m;
    Dfa out(m);
    for (unsigned i=0; i<n; i++)
        out[label[i]]={{label[g[i].to[0]],label[g[i].to[1]]},g[i].accept};
    for (unsigned u=0; u<n; u++) {
        assert(out[label[u]].accept==g[u].accept);
        for (unsigned b:{0u,1u}) assert(out[label[u]].to[b]==label[g[u].to[b]]);
    }
    return out;
}

unsigned sink(const Dfa& g) {
    for (unsigned i=0; i<g.size(); i++)
        if (!g[i].accept && g[i].to[0]==i && g[i].to[1]==i) return i;
    return g.size();  // the initial universal language has no rejecting sink
}

// Construct {x: D(x) <= K and F(x) is in the old language}.
// Modes 0,1,2 are A,B,C. Modes 3,4 are B,A just after C.
Dfa prepend(const Dfa& g, unsigned k, unsigned& peak) {
    unsigned stride=(k+1)*5, dead=sink(g);
    assert(g.size()<10000000 && k<=2);
    vector<unsigned> id(g.size()*stride);
    vector<unsigned> raw={0,0};
    // 0 is special: the very first emission will be discarded.
    // 1 is the rejecting sink. Index 2 onward encodes a product state.
    Dfa h={{{0,0},true},{{1,1},false}};
    constexpr unsigned modes[5]={0,1,2,1,0};
    unsigned table[6], word=11286;
    for (auto& r:table) { r=word%6; word/=6; }
    for (unsigned i=0; i<raw.size(); ++i) {
        if (i==1) continue;
        unsigned u=raw[i], a=u/stride, s=u%5, c=(u%stride)/5;
        // Flush the scanner at end of input. Zeros never add events.
        unsigned end=a, q=modes[s];
        while (q) {
            unsigned r=table[2*q];
            end=g[end].to[r%2];
            q=r/2;
        }
        h[i].accept=g[end].accept;
        for (unsigned b:{0u,1u}) {
            unsigned r=table[2*modes[s]+b];
            unsigned dest=i ? g[a].to[r%2] : 0;
            unsigned count=c+(s>=3 && b);
            if (count>k || dest==dead) { h[i].to[b]=1; continue; }
            unsigned mode=(s==2 ? 3+b : r/2);
            assert(modes[mode]==r/2);
            unsigned v=dest*stride+count*5+mode;
            if (!id[v]) {
                id[v]=raw.size();
                raw.push_back(v);
                h.push_back({});
            }
            h[i].to[b]=id[v];
        }
    }
    peak=max(peak,static_cast<unsigned>(h.size()));
    return minimize(h);
}

void dump(const Dfa& g, unsigned k, unsigned n) {
    cout<<"graph "<<k<<" "<<n<<" "<<g.size()<<"\n";
    for (auto& row:g) cout<<row.to[0]<<" "<<row.to[1]<<" "<<row.accept<<"\n";
}

int main() {
    constexpr array<unsigned,3> depths={13,31,128};
    for (unsigned k=0; k<depths.size(); ++k) {
        unsigned peak=0, reduced=0;
        Dfa g={{{0,0},true}};
        for (unsigned n=1; n<=depths[k]; ++n) {
            g=prepend(g,k,peak);
            reduced=max(reduced,static_cast<unsigned>(g.size()));
            if (n>=depths[k]-1) dump(g,k,n);
        }
        cerr<<"K="<<k<<" peak states before / after reduction: "<<peak<<" / "<<reduced<<endl;
    }
}
