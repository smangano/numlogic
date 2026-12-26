// A compact representation for the last 17 lifts. The prefix graph is
// frozen. For each prefix index store the sorted 0..16 bit suffixes still
// present. The last lift operates on candidates (suffix, bit) implicitly.
// Definitions here use the per-phase Graph, Row and parallel() of the driver.

namespace suffix {
using Word = uint16_t;
using Reverse = array<Row,2>;

struct Layer {
    vector<Id> offset;
    vector<Word> words;
    vector<Reverse> back;
    // Low/high nibbles count supports for children 0 and 1. Zero means
    // pending removal, 15 means already removed.
    vector<uint8_t> count, arcs, dirty;
    vector<Id> work;
    Id survivors = 0;
    Id find(Id v, Word w) const {
        Id a=offset[v], b=offset[v+1];
        if (a==b) return none;
        while (b-a>8) {
            Id mid=(a+b)/2;
            if (words[mid]<w) a=mid+1;
            else b=mid+1;
        }
        while (a<b && words[a]<w) ++a;
        return a<b && words[a]==w ? a : none;
    }
    void enqueue(Id v) {
        if (!dirty[v]) {
            dirty[v]=1;
            work.push_back(v);
        }
    }
    void remove_edge(Id v,Id i,int bit) {
        int shift=bit*4;
        if ((count[i]>>shift & 15)==15) return;
        count[i]-=1<<shift;
        if (!(count[i]>>shift & 15)) enqueue(v);
    }
    bool alive(Id i,int x) const {
        return (count[i]>>(4*x)&15)!=15;
    }
};

struct Scan {
    Word word;
    uint8_t q;
};

struct Lift {
    const vector<Phase>& base;
    vector<Layer> layers;
    int n, k=0;
    array<vector<Scan>,3> fwd, inv;

    explicit Lift(const vector<Phase>& p):base(p),layers(p.size()),n(int(p.size())) {
        if (n%2) fail("suffix mode requires an even number of phases");
        parallel(n,[&](int t) {
            Layer& l=layers[t];
            Id m=Id(base[t].g.size());
            l.words.resize(m);
            l.offset.resize(m+1);
            for (Id v=0;v<=m;++v) l.offset[v]=v;
            l.back.assign(m,Reverse{blank,blank});
            const auto& g=base[(t+n-1)%n].g;
            for (Id u=0;u<g.size();++u)
                for (int q=0;q<3;++q) {
                    Id a=g[u][q];
                    if (a!=none) l.back[a/2][a&1][q]=u;
                }
        });
    }

    void tables() {
        if (k>16) fail("suffix word overflow");
        for (int q=0;q<3;++q) {
            fwd[q].resize(1u<<k); inv[q].resize(1u<<k);
            for (Id x=0;x<(1u<<k);++x) {
                int s=q;
                Id y=0;
                for (int bit=0;bit<k;++bit) {
                    int b=((x>>bit)&1)^(s!=0);
                    s=b?(s+1)%3:0;
                    y|=Id(b)<<bit;
                }
                fwd[q][x]={Word(y),uint8_t(s)};
                inv[q][y]={Word(x),uint8_t(s)};
            }
        }
    }
    // At suffix length k, seek the edge (v,w) -> (u,z) starting in q.
    // Its low emission b makes the new destination child 2*index(u,z)+b.
    Id forward(int t,Id v,Word w,int q,Id& u) const {
        auto step=fwd[q][w];
        Id a=base[t].g[v][step.q];
        if (a==none) return none;
        u=a/2;
        Id out=step.word|((a&1)<<k);
        Id i=layers[(t+1)%n].find(u,Word(out>>1));
        return i==none ? none : 2*i+(out&1);
    }
    // Given the emitted low bit and the next suffix, recover the old
    // suffix by inverting the scanner on k bits. The remaining bit and
    // final state select the unique prefix predecessor for this q.
    Id backward(int t,Id v,Word w,int b,int q,Id& u) const {
        Id out=2*Id(w)+b;
        auto step=inv[q][out&((1u<<k)-1)];
        u=layers[t].back[v][out>>k][step.q];
        if (u==none) return none;
        return layers[(t+n-1)%n].find(u,step.word);
    }

    void initialize() {
        parallel(n,[&](int t) {
            auto& f=layers[t];
            if (f.words.size()>none/2) fail("candidate index overflow");
            f.count.assign(f.words.size(),0);
            f.arcs.resize(f.words.size());
            f.dirty.assign(base[t].g.size(),0);
        });
        parallel(n,[&](int t) {
            auto& f=layers[t];
            auto& dest=layers[(t+1)%n];
            for (Id v=0;v<base[t].g.size();++v) {
                for (Id i=f.offset[v];i<f.offset[v+1];++i) {
                    uint8_t mask=0;
                    for (int q=0;q<3;++q) {
                        Id u;
                        Id a=forward(t,v,f.words[i],q,u);
                        if (a==none) continue;
                        mask|=1<<q;
                        dest.count[a/2]+=(q==0?2:1)<<(4*(a&1));
                    }
                    f.arcs[i]=mask;
                }
            }
        });
    }

    // Even phases and odd phases alternate. A phase processes its own
    // pending deletions and writes only its neighbor's newly pending list.
    void peel(bool reverse) {
        parallel(n,[&](int t) {
            auto& f=layers[t];
            for (Id v=0;v<base[t].g.size();++v) {
                for (Id i=f.offset[v];i<f.offset[v+1];++i) {
                    if (reverse) {
                        int mask=f.arcs[i];
                        int a=mask&1;
                        int x=f.alive(i,0)?a+((mask>>2)&1):15;
                        int y=f.alive(i,1)?a+((mask>>1)&1):15;
                        f.count[i]=x+16*y;
                    }
                    if (!(f.count[i]&15) || !(f.count[i]>>4)) f.enqueue(v);
                }
            }
            if (reverse) vector<uint8_t>().swap(f.arcs);
        });
        while (any_of(layers.begin(),layers.end(),[](const Layer& l){return !l.work.empty();})) {
            for (int color=0;color<2;++color) parallel(n/2,[&](int part) {
                int t=2*part+color;
                auto& f=layers[t];
                auto& dest=layers[(t+(reverse?n-1:1))%n];
                for (Id v:f.work) {
                    f.dirty[v]=0;
                    for (Id i=f.offset[v];i<f.offset[v+1];++i) {
                        for (int b:{0,1}) {
                            if ((f.count[i]>>(4*b))&15) continue;
                            f.count[i]|=15<<(4*b);
                            for (int q=0;q<3;++q) {
                                Id u;
                                if (!reverse) {
                                    if (q && q!=2-b) continue;
                                    Id a=forward(t,v,f.words[i],q,u);
                                    if (a!=none) dest.remove_edge(u,a/2,a&1);
                                } else {
                                    Id j=backward(t,v,f.words[i],b,q,u);
                                    if (j==none) continue;
                                    if (q!=1) dest.remove_edge(u,j,0);
                                    if (q!=2) dest.remove_edge(u,j,1);
                                }
                            }
                        }
                    }
                }
                f.work.clear();
            });
        }
    }

    size_t lift() {
        tables();
        initialize();
        peel(false);
        peel(true);
        parallel(n,[&](int t) {
            Layer& f=layers[t];
            vector<Id>().swap(f.work);
            vector<uint8_t>().swap(f.dirty);
            Id live=0;
            for (uint8_t b:f.count) live+=((b&15)!=15)+((b>>4)!=15);
            f.survivors=live;
        });
        size_t sum=0;
        for (const auto& f:layers) sum+=f.survivors;
        return sum;
    }

    void advance() {
        if (k>=16) fail("cannot store another suffix bit");
        // Retire the old buffers in small batches to bound peak memory.
        for (int start=0;start<n;start+=4) parallel(min(n-start,4),[&](int part) {
            int t=start+part;
            auto& f=layers[t];
            vector<Word> next;
            next.reserve(f.survivors);
            for (Id v=0;v<base[t].g.size();++v) {
                Id begin=f.offset[v];
                f.offset[v]=Id(next.size());
                for (Id i=begin;i<f.offset[v+1];++i) {
                    if (f.alive(i,0)) next.push_back(Word(2*f.words[i]));
                    if (f.alive(i,1)) next.push_back(Word(2*f.words[i]+1));
                }
            }
            f.offset.back()=Id(next.size());
            if (next.size()!=f.survivors) fail("suffix count mismatch");
            f.words.swap(next);
            vector<uint8_t>().swap(f.count);
        });
        ++k;
    }

    // An A step on a new child x uses old state x at the layer above.
    Id tick(int t,Id& v,Id child) const {
        Id u;
        Id w=forward(t,v,layers[t].words[child/2],child&1,u);
        if (w==none || !layers[(t+1)%n].alive(w/2,w&1)) return none;
        v=u;
        return w;
    }
    vector<string> exact(laps::Stats* stats, int height) const {
        if (stats) {
            vector<Id> capacity(n);
            for (int t=0;t<n;++t) capacity[t]=2*Id(layers[t].words.size());
            stats->measure(capacity,[&](int t,auto record){
                const auto& f=layers[t];
                for (Id v=0;v<base[t].g.size();++v) {
                    for (Id x=2*f.offset[v];x<2*f.offset[v+1];++x) {
                        if (!f.alive(x/2,x&1)) continue;
                        Id u=v;
                        record(x,tick(t,u,x));
                    }
                }
            });
        }
        const auto& first=layers[0];
        Id m=2*Id(first.words.size());
        vector<Id> ret(m,none);
        Id groups=Id(base[0].g.size());
        constexpr Id chunk=2048;
        parallel(int((groups+chunk-1)/chunk),[&](int part){
            for (Id v=part*chunk;v<min(groups,(part+1)*chunk);++v) {
                for (Id x=2*first.offset[v];x<2*first.offset[v+1];++x) {
                    if (!first.alive(x/2,x&1)) continue;
                    Id u=v,y=x;
                    for (int t=0;t<n && y!=none;++t) y=tick(t,u,y);
                    ret[x]=y;
                }
            }
        });
        if (stats) stats->record(height,ret);
        vector<string> result;
        // Mark paths with a bit per vertex. Remove each path after testing.
        vector<bool> marked(m);
        for (Id x=0;x<m;++x) if (ret[x]!=none) {
            Id y=x;
            while (y!=none && ret[y]!=none && !marked[y]) {
                marked[y]=true;
                y=ret[y];
            }
            if (y!=none && ret[y]!=none) {
                Id a=y;
                Id v=Id(upper_bound(first.offset.begin(),first.offset.end(),a/2)-first.offset.begin()-1);
                string bits;
                do {
                    for (int t=0;t<n;++t) {
                        bits+=char('0'+(a&1));
                        a=tick(t,v,a);
                        if (a==none) fail("broken return");
                    }
                } while (a!=y);
                result.push_back(bits);
            }
            y=x;
            while (y!=none && ret[y]!=none) {
                Id z=ret[y]; ret[y]=none; y=z;
            }
        }
        sort(result.begin(),result.end());
        return result;
    }
};
}
