// Optional side log for SmallMachine1494BoundaryIndex.cpp. Called only after
// both peeling passes. All per-phase quantities use the original phase order.
// File format and reference implementation: SmallMachine1494LapCheck.py.
namespace laps {
struct Counts {
    uint64_t live=0, active=0, two=0, continuing=0, continuingTwo=0;
};
constexpr int depth=12;

struct Stats {
    ofstream file;
    vector<Counts> phase;

    // visit(t, record) emits the A-edge, or none, for each live source.
    // Each worker owns a source activity bitmap and the NEXT phase's
    // in-degree array. An A target has at most two predecessors, one for
    // each possible dropped bit. Pack both arrays to bound peak memory.
    template<class Visit> void measure(const vector<Id>& capacity, Visit visit) {
        int n=int(capacity.size());
        phase.assign(n,{});
        vector<vector<uint8_t>> active(n), incoming(n);
        parallel(n,[&](int t) {
            int u=(t+1)%n;
            active[t].assign((size_t(capacity[t])+7)/8,0);
            incoming[u].assign((size_t(capacity[u])+3)/4,0);
            Counts& a=phase[t];
            visit(t,[&](Id x,Id y) {
                ++a.live;
                if (y==none) return;
                ++a.active;
                active[t][x/8]|=1u<<(x%8);
                auto& d=incoming[u][y/4];
                int b=2*(y%4);
                if (((d>>b)&3)>=2) fail("A in-degree exceeds two");
                d+=1u<<b;
            });
        });
        parallel(n,[&](int t){
            uint64_t edges=0, two=0, keep=0, keepTwo=0;
            for (Id x=0;x<capacity[t];++x) {
                unsigned d=(incoming[t][x/4]>>(2*(x%4)))&3;
                edges+=d;
                two+=d==2;
                if ((active[t][x/8]>>(x%8))&1) {
                    keep+=d;
                    keepTwo+=d==2;
                }
            }
            if (edges!=phase[(t+n-1)%n].active) fail("incoming count mismatch");
            phase[t].two=two;
            phase[t].continuing=keep;
            phase[t].continuingTwo=keepTwo;
        });
    }

    // ret is the partial function on phase zero. Count all successful
    // starts with multiplicity one, even when their destinations coincide.
    // Images of successive powers are nested, so the greatest observed
    // depth at each destination suffices to recover all image sizes.
    void record(int height, const vector<Id>& ret) {
        array<uint64_t,depth> starts{}, ends{};
        vector<uint8_t> longest(ret.size(),0);
        uint64_t fixed=0, twice=0;
        for (Id x=0;x<ret.size();++x) {
            Id y=ret[x];
            if (y==none) continue;
            if (x==y) ++fixed;
            if (x<y && ret[y]==x) ++twice;
            for (int j=0;j<depth && y!=none;++j) {
                ++starts[j];
                if (longest[y]<j+1) longest[y]=uint8_t(j+1);
                y=ret[y];
            }
        }
        for (auto k:longest) if (k) ++ends[k-1];
        for (int j=depth-1;j>0;--j) ends[j-1]+=ends[j];
        file<<height<<' '<<fixed<<' '<<twice;
        for (auto v:starts) file<<' '<<v;
        for (auto v:ends) file<<' '<<v;
        for (const auto& f:phase)
            file<<' '<<f.live<<' '<<f.active<<' '<<f.two
                <<' '<<f.continuing<<' '<<f.continuingTwo;
        file<<endl;
        if (!file) fail("cannot write lap statistics");
    }
};
} // namespace laps
