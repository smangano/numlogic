// Census below a prescribed periodic scanner boundary. Only the entering
// states and emissions are input. Indices are local to one phase.
// Input: phase count, maximum height, then the 2*state+emission labels.
// Output: height, live vertices, largest phase, parity words starting in phase 0.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <limits>
#include <string>
#include <vector>
#ifdef __APPLE__
#include <dispatch/dispatch.h>
#endif
using namespace std;
using Id = uint32_t;
constexpr Id none = numeric_limits<Id>::max();
using Row = array<Id,3>;
constexpr Row blank = {none,none,none};
using Graph = vector<Row>;

template<class F> void parallel(int n, F task) {
#ifdef __APPLE__
    dispatch_apply_f(n, DISPATCH_APPLY_AUTO, &task, [](void* f, size_t i) {
        (*static_cast<F*>(f))(int(i));
    });
#else
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
    for (int i=0; i<n; ++i) task(i);
#endif
}

[[noreturn]] void fail(const char *s) {
    cerr << s << endl;
    exit(2);
}

// A row stores 2*next_index + bottom_emission for each entering state.
// In the next layer these values ARE destination indices. The two children
// 2*v,2*v+1 of a row (a,b,c) have destinations (a,c,a) and (b,a,a).
// Suppress parallel edges for pruning only. For each q the old destination
// plus the emitted bit determines its source (the raw scan is invertible).
struct Phase {
    Graph g;
    vector<uint8_t> degree;
    Graph back;
    vector<Id> queue[2], rank;
};

void trim(vector<Phase>& p) {
    int n = int(p.size());
    parallel(n,[&](int i) {
        auto& f = p[i];
        const auto& prev = p[(i+n-1)%n].g;
        size_t m = 2*f.g.size();
        f.degree.assign(m,0);
        f.back.assign(m,blank);
        for (Id v=0; v<prev.size(); ++v) {
            for (int q=0; q<3; ++q) {
                Id w = prev[v][q];
                if (w==none) continue;
                if (f.back[w][q]!=none) fail("non-injective raw scan");
                f.back[w][q] = v;
                f.degree[w] += q==0 ? 2 : 1;
            }
        }
        for (Id x=0; x<m; ++x)
            if (!f.degree[x]) f.queue[0].push_back(x);
    });
    // Each phase writes only its own counters and its own next queue.
    for (int step=0;;step^=1) {
        if (all_of(p.begin(),p.end(),[&](const Phase& f){return f.queue[step].empty();})) break;
        parallel(n,[&](int i) {
            auto& f = p[i];
            auto& prev = p[(i+n-1)%n];
            for (Id x:prev.queue[step]) {
                const auto& r = prev.g[x/2];
                for (Id w:{r[0],r[2-(x&1)]})
                    if (w!=none && !--f.degree[w]) f.queue[step^1].push_back(w);
            }
            prev.queue[step].clear();
        });
    }
    // No remaining vertex points into the removed sources. Reuse the
    // counters for outdegrees. Sinks cannot be predecessors of survivors.
    parallel(n,[&](int i) {
        auto& f = p[i];
        for (Id x=0; x<f.degree.size(); ++x) if (f.degree[x]) {
            const auto& r = f.g[x/2];
            f.degree[x] = (r[0]!=none) + (r[2-(x&1)]!=none);
            if (!f.degree[x]) f.queue[0].push_back(x);
        }
    });
    for (int step=0;;step^=1) {
        if (all_of(p.begin(),p.end(),[&](const Phase& f){return f.queue[step].empty();})) break;
        parallel(n,[&](int i) {
            auto& f = p[i];
            auto& next = p[(i+1)%n];
            auto erase = [&](Id x) {
                if (f.degree[x] && !--f.degree[x]) f.queue[step^1].push_back(x);
            };
            for (Id y:next.queue[step]) {
                const auto& r = next.back[y];
                if (r[0]!=none) {erase(2*r[0]); erase(2*r[0]+1);}
                if (r[1]!=none) erase(2*r[1]+1);
                if (r[2]!=none) erase(2*r[2]);
            }
            next.queue[step].clear();
        });
    }
    parallel(n,[&](int i){
        auto& f = p[i];
        Graph().swap(f.back);
        for (auto& q:f.queue) vector<Id>().swap(q);
        f.rank.resize(f.degree.size());
        Id k=0;
        for (Id x=0;x<f.rank.size();++x) f.rank[x]=f.degree[x]?k++:none;
        if (k>none/2) fail("phase index limit reached");
        vector<uint8_t>().swap(f.degree);
    });
    parallel(n,[&](int i) {
        auto& f=p[i];
        const auto& dst=p[(i+1)%n].rank;
        Id m=0;
        for (Id x:f.rank) m+=x!=none;
        Graph g(m);
        auto edge=[&](Id w,Id b)->Id {return w==none || dst[w]==none ? none : 2*dst[w]+b;};
        for (Id v=0;v<f.g.size();++v) {
            const auto [a,b,c]=f.g[v];
            Id i0=f.rank[2*v],i1=f.rank[2*v+1];
            if (i0!=none) g[i0]={edge(a,0),edge(c,1),edge(a,1)};
            if (i1!=none) g[i1]={edge(b,1),edge(a,0),edge(a,0)};
        }
        g.swap(f.g);
    });
    for (auto& f:p) vector<Id>().swap(f.rank);
}

#include "SmallMachine1494LapStats.h"

// Normally use the smallest phase. Statistics always start in phase zero.
// Return map from that phase to itself, keeping only transitions
// starting in A at every tick. A closed orbit meets every phase.
vector<string> exact(const vector<Phase>& p, laps::Stats* stats, int height) {
    int n=int(p.size());
    int t=int(min_element(p.begin(),p.end(),[](const Phase& a,const Phase& b){
        return a.g.size()<b.g.size();
    })-p.begin());
    if (stats) {
        t=0;
        vector<Id> capacity(n);
        for (int i=0;i<n;++i) capacity[i]=Id(p[i].g.size());
        stats->measure(capacity,[&](int i,auto record){
            const auto& g=p[i].g;
            for (Id x=0;x<g.size();++x) {
                Id a=g[x][0];
                record(x,a==none?none:a/2);
            }
        });
    }
    Id m=Id(p[t].g.size());
    vector<Id> ret(m);
    constexpr Id chunk=32768;
    parallel(int((m+chunk-1)/chunk),[&](int part){
        Id l=part*chunk,r=min(m,l+chunk);
        for (Id x=l;x<r;++x) ret[x]=x;
        for (int j=0;j<n;++j) {
            const auto& g=p[(j+t)%n].g;
            for (Id x=l;x<r;++x) if (ret[x]!=none) {
                Id w=g[ret[x]][0];
                ret[x]=w==none ? none : w/2;
            }
        }
    });
    if (stats) stats->record(height,ret);
    vector<string> words;
    vector<Id> mark(m,none);
    for (Id x=0;x<m;++x) if (mark[x]==none) {
        Id y=x;
        while (y!=none && mark[y]==none) {
            mark[y]=x; y=ret[y];
        }
        if (y==none || mark[y]!=x) continue;
        Id first=y;
        int phase=t;
        string bits;
        do {
            Id w=p[phase].g[y][0];
            if (w==none) fail("broken cycle");
            bits+=char('0'+(w&1));
            y=w/2; phase=(phase+1)%n;
        } while (y!=first || phase!=t);
        if (t) rotate(bits.begin(),bits.begin()+n-t,bits.end());
        words.push_back(bits);
    }
    sort(words.begin(),words.end());
    return words;
}

#include "SmallMachine1494Suffix.h"

// Usage: index [anchor [lap-log]]. Switch to implicit suffixes after anchor.
int main(int argc, char** argv){
    int n,H;
    if (!(cin>>n>>H) || n<1 || n>100000 || H<1 || H>100000) return 2;
    int anchor=argc>=2?atoi(argv[1]):H;
    if (argc>3 || anchor<1 || anchor>H || H-anchor>17) return 2;
    laps::Stats measurements;
    laps::Stats* stats=nullptr;
    if (argc==3) {
        measurements.file.open(argv[2]);
        if (!measurements.file) fail("cannot open lap log");
        stats=&measurements;
    }
    vector<Phase> p(n);
    for (auto& f:p) {
        int code;
        if (!(cin>>code) || code<0 || code>5) return 2;
        f.g.push_back(blank);
        f.g[0][code/2]=code%2;
    }
    for (int h=1; h<=anchor; ++h) {
        trim(p);
        size_t m=0,peak=0;
        for (const auto& f:p){ m+=f.g.size();peak=max(peak,f.g.size()); }
        auto words=exact(p,stats,h);
        cout<<h<<" "<<m<<" "<<peak;
        for (const auto& w:words) cout<<" "<<w;
        cout<<endl;
        if (!m) return 0;
    }
    if (H==anchor) return 0;
    suffix::Lift lift(p);
    for (int h=anchor+1;h<=H;++h) {
        size_t m=lift.lift(),peak=0;
        for (const auto& f:lift.layers) peak=max(peak,size_t(f.survivors));
        auto words=lift.exact(stats,h);
        cout<<h<<" "<<m<<" "<<peak;
        for (const auto& w:words) cout<<" "<<w;
        cout<<endl;
        if (!m || h==H) break;
        lift.advance();
    }
}
