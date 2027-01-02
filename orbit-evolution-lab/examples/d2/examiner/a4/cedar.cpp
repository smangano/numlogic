// Bounded SAT synthesis of an A4 graph, with one-step simulation witnesses.
// Build with clang++ -std=c++17 -O2 cedar.cpp -o cedar
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <queue>
#include <utility>
#include <vector>

namespace {
using Clock = std::chrono::steady_clock;
using Clause = std::vector<int>;

struct Machine {
    int a[6], label[9][4], next[9][4], first[9], second[9];
    explicit Machine(int code) {
        for (int &d : a) {
            d = code%6;
            code /= 6;
        }
        for (int k=0; k<9; ++k) {
            for (int l=0; l<4; ++l) {
                int x = a[2*(k/3)+l/2], y = a[2*(k%3)+l%2];
                label[k][l] = 2*(x%2)+y%2;
                next[k][l] = 3*(x/2)+y/2;
            }
        }
        for (int k=0; k<9; ++k) {
            first[k] = label[k][0];
            second[k] = label[next[k][0]][0];
        }
    }
};

// Tiny CDCL solver. Variables are positive integers, negative literals
// use unary minus. Two watched literals per non-unit clause.
struct Solver {
    struct Variable {
        int value=0, level=0, reason=-1;
        double score=0;
        bool seen=false;
    };
    std::vector<Variable> vars{Variable{}};
    std::vector<Clause> clauses;
    std::vector<std::vector<int>> watches;
    std::vector<int> trail, cuts;
    std::priority_queue<std::pair<double,int>> heap;
    std::size_t head=0;
    double bump=1;
    int conflicts=0;
    bool valid=true;

    int fresh(double bias=0) {
        int x=vars.size();
        vars.push_back({});
        vars[x].score=bias;
        watches.resize(2*x+2);
        return x;
    }
    int at(int lit) const {
        int v=vars[std::abs(lit)].value;
        return lit<0 ? -v : v;
    }
    int idx(int lit) const {
        return 2*std::abs(lit)+(lit<0);
    }
    void enqueue(int lit,int reason) {
        auto &v=vars[std::abs(lit)];
        v.value=lit>0?1:-1;
        v.reason=reason;
        v.level=cuts.size();
        trail.push_back(lit);
    }
    int add(Clause c) {
        if(c.size()<2) {
            if(c.empty() || at(c[0])<0) valid=false;
            else if(!at(c[0])) enqueue(c[0],-1);
            return -1;
        }
        int id=clauses.size();
        for(int i=0;i<2;++i) watches[idx(c[i])].push_back(id);
        clauses.push_back(std::move(c));
        return id;
    }
    int propagate() {
        while(head<trail.size()) {
            int f=-trail[head++];
            auto &ws=watches[idx(f)];
            std::size_t i=0;
            while(i<ws.size()) {
                int id=ws[i];
                auto &c=clauses[id];
                if(c[0]==f) std::swap(c[0],c[1]);
                if(at(c[0])>0) { ++i; continue; }
                std::size_t j=2;
                while(j<c.size() && at(c[j])<0) ++j;
                if(j<c.size()) {
                    std::swap(c[1],c[j]);
                    watches[idx(c[1])].push_back(id);
                    ws[i]=ws.back();
                    ws.pop_back();
                } else if(at(c[0])<0) return id;
                else {
                    enqueue(c[0],id);
                    ++i;
                }
            }
        }
        return -1;
    }
    void back(int level) {
        if(level>=int(cuts.size())) return;
        std::size_t size=cuts[level];
        while(trail.size()>size) {
            int x=std::abs(trail.back());
            vars[x].value=0;
            heap.push({vars[x].score,x});
            trail.pop_back();
        }
        head=size;
        cuts.resize(level);
    }
    void resetHeap(double scale=1.0) {
        heap={};
        for(int x=1; x<int(vars.size()); ++x) {
            vars[x].score*=scale;
            if(!vars[x].value) heap.push({vars[x].score,x});
        }
    }
    // Resolve on the latest assigned literal at the current decision level
    // until the learned clause has just one literal from that level.
    void learn(int id) {
        Clause learnt{0};
        int here=0, last=trail.size(), p=0;
        do {
            for(int lit:clauses[id]) {
                int x=std::abs(lit);
                Variable &v=vars[x];
                if(v.seen || !v.level || x==std::abs(p)) continue;
                v.seen=true;
                v.score+=bump;
                if(v.level==int(cuts.size())) ++here;
                else learnt.push_back(lit);
            }
            do p=trail[--last]; while(!vars[std::abs(p)].seen);
            auto &v=vars[std::abs(p)];
            v.seen=false;
            id=v.reason;
        } while(--here);
        learnt[0]=-p;
        int level=0;
        for(int i=1; i<int(learnt.size()); ++i) {
            auto &v=vars[std::abs(learnt[i])];
            v.seen=false;
            if(v.level>level) {
                level=v.level;
                std::swap(learnt[i],learnt[1]);
            }
        }
        back(level);
        int why=add(std::move(learnt));
        if(why>=0) enqueue(-p,why);
        bump*=1.05;
        if(bump>1e90) { resetHeap(1e-90); bump*=1e-90; }
    }
    enum Result { sat, unsat, limit };
    Result solve(int budget, Clock::time_point until) {
        if(!valid) return unsat;
        resetHeap();
        int restart=100, polls=0;
        for(;;) {
            if(++polls%1024==0 && Clock::now()>=until) return limit;
            int id=propagate();
            if(id>=0) {
                if(cuts.empty()) return unsat;
                if(++conflicts>=budget || Clock::now()>=until) return limit;
                learn(id);
                if(heap.size()>4*vars.size()) resetHeap();
                if(conflicts==restart) {
                    back(0);
                    restart+=100+restart/4;
                }
                continue;
            }
            int x=0;
            while(!heap.empty()) {
                auto [score,v]=heap.top();
                heap.pop();
                if(!vars[v].value && score==vars[v].score) { x=v;break; }
            }
            if(!x) return sat;
            cuts.push_back(trail.size());
            enqueue(-x,-1);
        }
    }
};

// A few unmerged images of the mandatory relation give short, forced
// walks for seeding the SAT model. Symbol l=2*i+j tracks both input bits.
// Only retain the largest zero-y rank encountered; no sampled graph is used.
int lowerRank(const Machine &a) {
    struct Node { int label[2], dst[2]; };
    std::vector<Node> graph{{{0,1},{0,1}},{{2,3},{0,1}}};
    std::vector<int> roots{0,1};
    int lower=1;
    for(int depth=1;depth<=5;++depth) {
        std::vector<int> ids(graph.size()*9,-1), reached, starts;
        auto step=[&](int s,int k,int b) {
            int l=graph[s].label[b];
            int j=9*graph[s].dst[b]+a.next[k][l];
            if(ids[j]<0) {
                ids[j]=reached.size();
                reached.push_back(j);
            }
            return ids[j];
        };
        for(int s:roots) for(int b=0;b<2;++b) starts.push_back(step(s,0,b));
        std::vector<Node> image;
        for(std::size_t h=0;h<reached.size();++h) {
            int s=reached[h]/9,k=reached[h]%9;
            Node p{};
            for(int b=0;b<2;++b) {
                p.label[b]=a.label[k][graph[s].label[b]];
                p.dst[b]=step(s,k,b);
            }
            image.push_back(p);
        }
        std::vector<int> rank(image.size());
        for(int round=0;round<24;++round) {
            bool changed=false;
            for(int s=int(image.size())-1;s>=0;--s) for(int b=0;b<2;++b) {
                int l=image[s].label[b],d=rank[image[s].dst[b]];
                if(l&1) continue;
                int r=d ? d+1 : l/2;
                if(r>rank[s]) {
                    rank[s]=r;
                    lower=std::max(lower,r);
                    changed=true;
                }
            }
            if(!changed) break;
        }
        graph.swap(image);
        roots.swap(starts);
    }
    return lower;
}

constexpr int cap=24;
using Bits=unsigned;
Bits bit(int x) { return Bits(1)<<x; }
int first(Bits b) { return __builtin_ctz(b); }

struct Graph {
    int n=0;
    Bits finals=0, edge[cap][4]{};
    bool accepts(int u,int i,int j) const {
        for(Bits vs=edge[u][i];vs;vs&=vs-1)
            if(edge[first(vs)][j]&finals) return true;
        return false;
    }

    // Re-check the graph independently of the Boolean model. The bound is
    // the least solution of the zero-y inequalities. The rest computes
    // greatest simulation including the two literal flush transitions.
    bool check(const Machine &a, bool checkSize=false) const {
        if((finals&3)!=2) return false;
        for(int l=0;l<4;++l)
            if(!(edge[0][l]&edge[1+l/2][l]&bit(1+l%2))) return false;
        unsigned long long b[cap]{};
        for(int i=0;i<=n;++i) {
            bool changed=false;
            for(int s=0;s<n;++s) for(int l:{0,2})
                for(Bits ts=edge[s][l];ts;ts&=ts-1) {
                    auto x=2*b[first(ts)]+l/2;
                    if(x>b[s]) {
                        if(x>=(1ull<<62)) return false;
                        b[s]=x;
                        changed=true;
                    }
                }
            if(!changed) break;
            if(i==n) return false;
        }
        Bits sim[cap][9]{};
        for(int s=0;s<n;++s) for(int k=0;k<9;++k) for(int u=0;u<n;++u)
            if(!(finals&bit(s)) || accepts(u,a.first[k],a.second[k]))
                sim[s][k]|=bit(u);
        bool changed=true;
        while(changed) {
            changed=false;
            for(int s=0;s<n;++s) for(int k=0;k<9;++k)
                for(Bits us=sim[s][k];us;us&=us-1) {
                    int u=first(us);
                    bool ok=true;
                    for(int l=0;l<4 && ok;++l)
                        for(Bits ts=edge[s][l];ts;ts&=ts-1)
                            if(!(edge[u][a.label[k][l]]&sim[first(ts)][a.next[k][l]])) {
                                ok=false;
                                break;
                            }
                    if(!ok) {
                        sim[s][k]^=bit(u);
                        changed=true;
                    }
                }
        }
        for(int l=0;l<4;++l)
            for(Bits ts=edge[0][l];ts;ts&=ts-1)
                if(!(sim[first(ts)][a.next[0][l]]&1)) return false;
        if(checkSize) {
            // Conservative. Count the entire greatest simulation and leave
            // room for the parent's header, including a 192-element orbit.
            int m=0, rows=0;
            for(int s=0;s<n;++s) {
                for(int l=0;l<4;++l) m+=__builtin_popcount(edge[s][l]);
                for(int k=0;k<9;++k) rows+=__builtin_popcount(sim[s][k]);
            }
            if(m+rows+4>4096 || 4*m+5*rows+3*n+193>16384) return false;
        }
        return true;
    }

    void trim(const Machine &a,Clock::time_point until) {
        for(int s=n-1;s>1;--s) if(finals&bit(s)) {
            finals^=bit(s);
            if(!check(a)) finals^=bit(s);
        }
        for(int s=n-1;s>=0;--s) for(int l=0;l<4;++l)
            for(Bits ts=edge[s][l];ts;ts&=ts-1) {
                if(Clock::now()>=until) return;
                Bits b=bit(first(ts));
                edge[s][l]^=b;
                if(!check(a)) edge[s][l]^=b;
            }
    }

    void emit() const {
        int m=0;
        for(int s=0;s<n;++s) for(int l=0;l<4;++l)
            m+=__builtin_popcount(edge[s][l]);
        std::cout<<n<<' '<<__builtin_popcount(finals)<<' '<<m;
        for(Bits fs=finals;fs;fs&=fs-1) std::cout<<' '<<first(fs);
        for(int s=0;s<n;++s) for(int l=0;l<4;++l)
            for(Bits ts=edge[s][l];ts;ts&=ts-1)
                std::cout<<' '<<s<<' '<<l/2<<' '<<l%2<<' '<<first(ts);
        std::cout<<'\n';
    }
};

struct Encoding {
    int n;
    Solver sat;
    int e[cap][4][cap]{}, w[cap][9][cap]{}, f[cap]{}, rank[cap][cap]{};
    int accepts[cap][4]{};
    int pair[cap][9][cap][4]{}, flush[cap][4][4]{};

    // Existential support for a matching step, shared across obligations.
    // k >= 0 requires W(s,k,v) at the endpoint v, k = -2 requires F(v),
    // k = -1 requires a second step on symbol s to an accepting state.
    // Positive support is enough, since callers only demand the gate.
    int disj(int &gate, int u, int l, int s, int k) {
        if(gate) return gate;
        gate=sat.fresh();
        Clause c{-gate};
        for(int v=0;v<n;++v) {
            int z=sat.fresh();
            sat.add({-z,e[u][l][v]});
            int r=(k>=0 ? w[s][k][v] : k==-1 ? accepts[v][s] : f[v]);
            sat.add({-z,r});
            c.push_back(z);
        }
        sat.add(std::move(c));
        return gate;
    }

    Encoding(const Machine &a,int size,int lower):n(size) {
        for(int s=0;s<n;++s) {
            f[s]=sat.fresh(0.2);
            for(int l=0;l<4;++l) for(int t=0;t<n;++t)
                e[s][l][t]=sat.fresh(0.4);
            for(int d=1;d<n;++d) rank[s][d]=sat.fresh(0.1);
            for(int k=0;k<9;++k) for(int u=0;u<n;++u)
                w[s][k][u]=sat.fresh(0.3);
        }
        sat.add({-f[0]}); sat.add({f[1]});
        for(int l=0;l<4;++l) {
            sat.add({e[0][l][1+l%2]});
            sat.add({e[1+l/2][l][1+l%2]});
            for(int t=0;t<n;++t)
                sat.add({-e[0][l][t],w[t][a.next[0][l]][0]});
        }
        // An all-y-zero walk ending in x=1 at place d forces rank[s][d].
        // Repeating a state on such a walk makes finite B impossible,
        // so n-1 places suffice. The bits can overestimate actual rank.
        for(int s=0;s<n;++s) {
            for(int d=1;d<n;++d) {
                if(d>1) sat.add({-rank[s][d],rank[s][d-1]});
                if(s>=4) sat.add({-rank[s-1][d],rank[s][d]});
            }
            for(int t=0;t<n;++t) {
                sat.add({-e[s][2][t],rank[s][1]});
                for(int l:{0,2}) {
                    for(int d=1;d+1<n;++d)
                        sat.add({-e[s][l][t],-rank[t][d],rank[s][d+1]});
                    sat.add({-e[s][l][t],-rank[t][n-1]});
                }
            }
        }
        sat.add({-rank[1][1]});
        // A longest positive walk attains every smaller rank on its
        // suffixes. We can choose ranks with no gaps and order the free
        // states by rank, since only 0, 1 and 2 have distinguished roles.
        for(int d=1;d<n;++d) {
            Clause witnesses;
            int used=sat.fresh();
            if(d<=lower) sat.add({used});
            for(int s=0;s<n;++s) {
                sat.add({-rank[s][d],used});
                int exact=sat.fresh();
                sat.add({-exact,rank[s][d]});
                if(d+1<n) sat.add({-exact,-rank[s][d+1]});
                witnesses.push_back(exact);
            }
            witnesses.push_back(-used);
            sat.add(std::move(witnesses));
        }
        for(int s=3;s<n;++s) for(int t=s;t<n;++t) {
            sat.add({-e[s][2][t]});
            sat.add({-e[s][0][t],-rank[t][1]});
        }
        for(int s=0;s<n;++s) for(int l=0;l<4;++l)
            disj(accepts[s][l],s,l,0,-2);
        for(int s=0;s<n;++s) for(int k=0;k<9;++k) for(int u=0;u<n;++u) {
            int h=a.first[k],b=a.second[k];
            int g=disj(flush[u][h][b],u,h,b,-1);
            sat.add({-w[s][k][u],-f[s],g});
            for(int l=0;l<4;++l) for(int t=0;t<n;++t) {
                int j=a.next[k][l],m=a.label[k][l];
                int p=disj(pair[t][j][u][m],u,m,t,j);
                sat.add({-w[s][k][u],-e[s][l][t],p});
            }
        }
    }

    Graph graph() const {
        Graph g;
        g.n=n;
        for(int s=0;s<n;++s) {
            if(sat.at(f[s])>0) g.finals|=bit(s);
            for(int l=0;l<4;++l) for(int t=0;t<n;++t)
                if(sat.at(e[s][l][t])>0) g.edge[s][l]|=bit(t);
        }
        return g;
    }
};
}

int main(int argc,char **argv) {
    if(argc!=2) return 0;
    int code=std::atoi(argv[1]);
    if(code<0 || code>=46656) return 0;
    const Machine a(code);
    auto until=Clock::now()+std::chrono::seconds(20);
    int lower=lowerRank(a);
    std::cerr<<"projected rank="<<lower<<"\n";
    int sizes=0, cutoffs=0;
    for(int n=std::max(3,lower+1); n<=cap && Clock::now()<until; ++n) {
        Encoding enc(a,n,lower);
        auto res=enc.sat.solve(5000,until);
        ++sizes;
        if(res==Solver::limit) ++cutoffs;
        if(res==Solver::sat) {
            Graph g=enc.graph();
            if(!g.check(a)) {
                std::cerr<<"rejected invalid model\n";
                continue;
            }
            g.trim(a,until);
            if(!g.check(a,true)) {
                std::cerr<<"conservative certificate size limit exceeded\n";
                continue;
            }
            std::cerr<<"candidate n="<<n<<" conflicts="<<enc.sat.conflicts<<"\n";
            g.emit();
            return 0;
        }
    }
    std::cerr<<"miss, sizes tried="<<sizes<<" limited="<<cutoffs
             <<" deadline="<<(Clock::now()>=until)<<"\n";
    std::cout<<"NONE\n";
}
