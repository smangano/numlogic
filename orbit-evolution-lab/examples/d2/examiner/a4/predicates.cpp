// Forward predicate-language abstraction, with exact word counterexamples.
// A finite graph accepts paired bits low first. Label 2*i+j encodes (i,j).
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using V = vector<int>;
using Key = array<int,3>;
struct Node {
    bool end = false;
    set<pair<int,int>> arcs;
};
using G = vector<Node>;
int tr[6];
int flush(int p) { return tr[2*p]%2 + 2*(tr[tr[2*p]/2*2]%2); }
int finish(int p, int r, int k) { return 2*(flush(p)>>k & 1) + (flush(r)>>k & 1); }
Key step(int p, int r, int l) {
    int a=tr[2*p+l/2], b=tr[2*r+l%2];
    return {a/2,b/2,2*(a%2)+b%2};
}
G shiftGraph() {
    G g(3);
    g[1].end=true;
    for (int l=0;l<4;l++) for(int s : {0,1+l/2})
        g[s].arcs.emplace(l,1+l%2);
    return g;
}
int sizeE(const G& g) {
    int n=0;
    for(auto& q:g) n += int(q.arcs.size());
    return n;
}
void output(const G& g) {
    int k=0;
    for(auto& q:g) k+=q.end;
    cout<<g.size()<<" "<<k<<" "<<sizeE(g)<<"\n";
    for(int s=0;s<int(g.size());s++) if(g[s].end) cout<<s<<" ";
    cout<<"\n";
    for(int s=0;s<int(g.size());s++) for(auto [l,t]:g[s].arcs)
        cout<<s<<" "<<l/2<<" "<<l%2<<" "<<t<<"\n";
}

// Exact union of g and its one-step image. Consume the dropped pair at
// the root, then carry both scanner states. Append exactly two flush bits.
G image(const G& g) {
    G h=g;
    auto add=[&](){ int x=int(h.size()); h.emplace_back(); return x; };
    map<Key,int> ids;
    queue<Key> work;
    auto node=[&](Key k) {
        if(!ids.count(k)) { ids[k]=add(); work.push(k); }
        return ids[k];
    };
    int leaf=add();
    h[leaf].end=true;
    V tail(4,-1);
    auto extend=[&](int u, int s, int p, int r) {
        if(g[s].end){
            int l=finish(p,r,1);
            if(tail[l]<0) {
                tail[l]=add();
                h[tail[l]].arcs.emplace(l,leaf);
            }
            h[u].arcs.emplace(finish(p,r,0),tail[l]);
        }
        for(auto [l,t]:g[s].arcs){
            auto [a,b,c]=step(p,r,l);
            int v=node({t,a,b});
            h[u].arcs.emplace(c,v);
        }
    };
    for(auto [l,t]:g[0].arcs){
        auto [p,r,_]=step(0,0,l);
        extend(0,t,p,r);
    }
    while(!work.empty()){
        auto k=work.front(); work.pop();
        extend(ids.at(k),k[0],k[1],k[2]);
    }
    return h;
}

// Successive columns are singleton suffix predicates. Every suffix
// appears before the word that depends on it. Never merge state zero.
struct Predicates {
    map<string,int> ids;
    vector<pair<int,int>> steps;
    bool refine(string word) {
        auto n=ids.size();
        for(int j=int(word.size())-1;j>=0;--j){
            string suffix=word.substr(j);
            if(ids.count(suffix)) continue;
            int prev=j+1==int(word.size()) ? 0 : ids.at(suffix.substr(1));
            steps.emplace_back(word[j]-'0',prev);
            ids.emplace(suffix,int(steps.size()));
        }
        return ids.size()!=n;
    }
    // Record the longest zero-partner prefix ending in (1,0),
    // truncated to 64. Suffix predicates refine these classes.
    G collapse(const G& g) const {
        vector<string> sig(g.size(),string(1+steps.size(),0));
        for(int q=0;q<int(g.size());++q) sig[q][0]=g[q].end;
        for(int j=0;j<int(steps.size());++j){
            auto [l,k]=steps[j];
            for(int q=0;q<int(g.size());++q){
                for(auto [a,t]:g[q].arcs) if(l==a && sig[t][k]){
                    sig[q][j+1]=1; break;
                }
            }
        }
        vector<unsigned long long> mask(g.size());
        for(int i=0;i<64;i++){
            auto before=mask;
            for(int s=0;s<int(g.size());++s) for(auto [l,t]:g[s].arcs)
                if(!(l%2)) mask[s] |= (before[t]<<1) | (l>>1);
            if(before==mask) break;
        }
        for(int s=0;s<int(g.size());++s)
            sig[s].push_back(char(mask[s] ? 64-__builtin_clzll(mask[s]) : 0));
        map<string,int> block;
        V f(g.size());
        G h(1);
        for(int s=1;s<int(g.size());s++){
            auto ins=block.emplace(sig[s],int(h.size()));
            if(ins.second) h.emplace_back();
            f[s]=ins.first->second;
        }
        // Old states 1 and 2 are visited first and differ on the empty word.
        for(int s=0;s<int(g.size());++s){
            h[f[s]].end=g[s].end;
            for(auto [l,t]:g[s].arcs) h[f[s]].arcs.emplace(l,f[t]);
        }
        return h;
    }
};

// A path of D zero partner bits then (1,0) forces B >= 2^D.
// A conflict at D < 63 is a refinement signal, not a rejection by A4.
// Return an accepted word with that factor, including its prefix and tail.
string bad(const G& g,int D) {
    using Pos=pair<int,int>;
    map<Pos,pair<Pos,int>> back;
    queue<Pos> todo;
    todo.push({0,0}); back[{0,0}]={{0,0},0};
    while(!todo.empty()) {
        auto u=todo.front(); todo.pop();
        auto [s,k]=u;
        if(k==D+1 && g[s].end) {
            string w;
            while(u!=Pos{0,0}){
                auto [p,l]=back.at(u); w+=char('0'+l); u=p;
            }
            reverse(w.begin(),w.end()); return w;
        }
        for(auto [l,t]:g[s].arcs){
            int next=(k==D+1 || (k==D && l==2))?D+1:(l%2?0:min(k+1,D));
            Pos v{t,next};
            if(back.emplace(v,make_pair(u,l)).second) todo.push(v);
        }
    }
    return {};
}

bool accepts(const G& g, const string& w) {
    set<int> cur{0};
    for(char c:w){
        set<int> to;
        for(int s:cur) for(auto [l,t]:g[s].arcs) if(c=='0'+l) to.insert(t);
        swap(cur,to);
        if(cur.empty()) break;
    }
    for(int s:cur) if(g[s].end) return true;
    return false;
}

// Recover one accepted input that rewrites to w, or show w is spurious
// at this quotient. Old words survive in the union without a tick.
string pre(const G& g, const string& w) {
    if(accepts(g,w)) return w;
    if(w.size()<2) return {};
    map<Key,string> cur;
    for(auto [l,t]:g[0].arcs){
        auto [p,r,_]=step(0,0,l);
        cur.emplace(Key{t,p,r},string(1,char('0'+l)));
    }
    for(int i=0;i<int(w.size())-2;i++){
        map<Key,string> next;
        for(auto& [k,u]:cur) for(auto [l,t]:g[k[0]].arcs){
            auto [p,r,y]=step(k[1],k[2],l);
            if(w[i]=='0'+y) next.emplace(Key{t,p,r},u+char('0'+l));
        }
        cur.swap(next);
        if(cur.empty()) return {};
    }
    for(auto& [k,u]:cur)
        if(g[k[0]].end && w[w.size()-2]=='0'+finish(k[1],k[2],0)
                         && w.back()=='0'+finish(k[1],k[2],1)) return u;
    return {};
}

// Language inclusion alone would not justify A4. Reject a fixed point
// unless all the root images are simulated, including both flush digits.
bool simulates(const G& g) {
    int n=int(g.size());
    vector<vector<char>> ok(9*n, vector<char>(n,1));
    for(int s=0;s<n;s++) if(g[s].end) for(int p=0;p<3;p++) for(int r=0;r<3;r++){
        for(int u=0;u<n;u++){
            bool yes=false;
            for(auto [a,v]:g[u].arcs) if(a==finish(p,r,0))
                for(auto [b,w]:g[v].arcs) if(b==finish(p,r,1)&&g[w].end) yes=true;
            ok[s*9+3*p+r][u]=yes;
        }
    }
    bool changed=true;
    while(changed){
        changed=false;
        for(int s=0;s<n;s++) for(int p=0;p<3;p++) for(int r=0;r<3;r++){
            int f=9*s+3*p+r;
            for(int u=0;u<n;u++) if(ok[f][u]){
                for(auto [l,t]:g[s].arcs){
                    auto [a,b,d]=step(p,r,l);
                    bool found=false;
                    for(auto [z,v]:g[u].arcs)
                        if(z==d && ok[9*t+3*a+b][v]) { found=true; break; }
                    if(!found){ ok[f][u]=false;changed=true;break; }
                }
            }
        }
        for(auto [l,t]:g[0].arcs) {
            auto [p,r,_]=step(0,0,l);
            if(!ok[9*t+3*p+r][0]) return false;
        }
    }
    return true;
}

int main(int argc, char** argv) {
    if(argc!=2) return 2;
    int c=stoi(argv[1]);
    for(int& a:tr){ a=c%6; c/=6; }
    Predicates P;
    int D=4;
    for(int trial=0; trial<256; ++trial){
        vector<G> levels{shiftGraph()};
        bool refined=false;
        for(int round=1; round<=60; ++round){
            G raw=image(levels.back());
            G g=P.collapse(raw);
            int edges=sizeE(g);
            cerr<<"trial="<<trial<<" predicates="<<P.steps.size()<<" round="<<round
                <<" states="<<g.size()<<" edges="<<edges;
            if(edges>4092 || g.size()>4095) {
                cerr<<" graph budget\n"; cout<<"NONE\n";return 0;
            }
            string w=bad(g,D);
            if(w.empty()){
                if(simulates(g)){
                    cerr<<" simulated\n";output(g);return 0;
                }
                cerr<<" continue\n";
                levels.push_back(std::move(g));
                continue;
            }
            if(D<63 && bad(g,63).empty() && simulates(g)){
                cerr<<" simulated\n";output(g);return 0;
            }
            cerr<<" conflict="<<w.size();
            for(int j=round-1;j>=0;--j){
                string u=pre(levels[j],w);
                if(u.empty()){
                    if(!accepts(image(levels[j]),w) && P.refine(w)){
                        cerr<<" refine="<<j+1<<" witness="<<w;
                        refined=true;
                    }
                    break;
                }
                w=u;
            }
            if(!refined && D<63){ D=min(63,2*D); refined=true; cerr<<" increase="<<D; }
            cerr<<"\n";break;
        }
        if(!refined || P.steps.size()>4096) break;
    }
    cerr<<"stopped\n";cout<<"NONE\n";
}
