// Mica - search over approximations to the synchronized image.
// State labels are hints for merging only. A separate simulation checks closure.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Bits=uint64_t;
using Ints=vector<int>;
using Time=chrono::steady_clock;
Time::time_point until;
struct Limit {};
void budget(){if(Time::now()>until) throw Limit{};}

struct Machine {
    int d[6], flush[3], go[9][4], label[9][4], f0[9], f1[9], seedSize;
    int step(int c,int a) const {return go[c][a];}
    int bit(int c,int a) const {return label[c][a];}
    bool read(int code) {
        for(int& v:d){v=code%6;code/=6;}
        for(int q=0;q<3;q++) flush[q]=d[2*q]%2+2*(d[2*(d[2*q]/2)]%2);
        for(int q=0;q<3;q++) if(flush[q]!=d[2*q]%2+2*flush[d[2*q]/2]) return false;
        for(int c=0;c<9;c++){
            int i=flush[c/3], j=flush[c%3];
            f0[c]=2*(i%2)+j%2; f1[c]=2*(i/2)+j/2;
            for(int a=0;a<4;a++){
                int u=d[2*(c/3)+a/2], v=d[2*(c%3)+a%2];
                go[c][a]=3*(u/2)+v/2;
                label[c][a]=2*(u%2)+v%2;
            }
        }
        set<Bits> seeds;
        Bits x=0;
        while(seeds.insert(x).second) {
            if(x>=Bits(1)<<60 || seeds.size()>192) return false;
            Bits v=0,w=1;
            int q=0;
            while(x){
                int u=d[2*q+(x%2)]; q=u/2;
                v+=w*(u%2); x/=2; w*=2;
            }
            x=(v+w*flush[q])/2;
        }
        seedSize=int(seeds.size());
        return true;
    }
} machine;

struct State {
    Ints out; // edge = four times destination plus pair of bits
    bool final=false;
    void add(int e) {if(find(out.begin(),out.end(),e)==out.end()) out.push_back(e);}
};
using Graph=vector<State>;
int edges(const Graph& g){int m=0;for(auto& s:g)m+=s.out.size();return m;}
Graph start(){
    Graph g(3);g[1].final=true;
    for(int a=0;a<4;a++){
        int e=4*(1+a%2)+a;
        g[0].add(e);g[a/2+1].add(e);
    }
    return g;
}
void emit(const Graph& g){
    Ints f;
    for(int i=0;i<g.size();i++) if(g[i].final)f.push_back(i);
    cout<<g.size()<<" "<<f.size()<<" "<<edges(g);
    for(int i:f) cout<<" "<<i;
    for(int i=0;i<g.size();i++)for(int e:g[i].out)cout<<" "<<i<<" "<<(e/2%2)<<" "<<e%2<<" "<<e/4;
    cout<<"\n";
}
void saturate(Graph& g){
    // Add redundant finals where a zero-extended word reaches acceptance.
    bool change;
    do{
        change=false;
        for(int i=1;i<g.size();i++)if(!g[i].final){
            for(int e:g[i].out)if(e%4==0&&g[e/4].final){g[i].final=true;change=true;break;}
        }
    }while(change);
}
// Align x's next bit with y's current bit. Roots 0 and 1 remember
// the low x bit, and state 2 loops on equality. The final test uses
// the original, unaligned convention, including all eight seed edges.
Graph aligned_start(){
    Graph g(3);
    for(auto& s:g){s.final=true;s.add(8);s.add(11);}
    return g;
}
Graph unalign(const Graph& g){
    Graph h=start();
    auto id=[](int q,int b){return q==2?1+b:q<2?3+2*q+b:1+2*q+b;};
    h.resize(1+2*g.size());
    for(int i=0;i<2;i++)for(int j=0;j<2;j++)h[0].add(4*id(i,j)+2*i+j);
    for(int q=0;q<g.size();q++){
        h[id(q,0)].final=g[q].final;
        for(int e:g[q].out)for(int j=0;j<2;j++)
            h[id(q,e%2)].add(4*id(e/4,j)+(e&2)+j);
    }
    return h;
}
struct Image {
    Ints id, roots, pair;
    vector<std::pair<int,int>> need;
    Graph h;
    int n;
    int node(int s,int c){
        int z=s*9+c;
        if(id[z]<0){
            id[z]=int(h.size());
            h.emplace_back();
            pair.push_back(z);
        }
        return id[z];
    }
    explicit Image(const Graph& g,bool aligned=false):id(g.size()*9,-1),pair(g.size(),-1),h(g),n(g.size()){
        if(aligned){
            set<std::pair<int,int>> init;
            for(int i=0;i<2;i++)for(int e:g[i].out){
                int c=machine.step(0,2*i)/3*3;
                int v=node(e/4,machine.step(c,e%4));
                init.emplace(v,machine.bit(c,e%4)/2);
            }
            need.assign(init.begin(),init.end());
        } else for(int e:g[0].out){
            int v=node(e/4,machine.step(0,e%4));
            if(find(roots.begin(),roots.end(),v)==roots.end())need.emplace_back(v,0),roots.push_back(v);
        }
        for(int q=n;q<h.size();q++){
            int s=pair[q]/9, c=pair[q]%9;
            h[q].final=g[s].final&&machine.f0[c]==0&&machine.f1[c]==0;
            for(int e:g[s].out){
                int t=node(e/4,machine.step(c,e%4));
                h[q].add(t*4+machine.bit(c,e%4));
            }
        }
    }
};
bool bounds(const Graph& g,vector<Bits>& b){
    b.assign(g.size(),0);
    for(int round=0;round<=63;round++){
        bool change=false;
        for(int i=int(g.size())-1;i>=0;i--){
            Bits prev=b[i];
            for(int e:g[i].out)if(e%2==0)b[i]=max(b[i],2*b[e/4]+(e/2)%2);
            if(b[i]>=Bits(1)<<62) return false;
            change|=(prev!=b[i]);
        }
        if(!change)return true;
    }
    return false;
}

// Greatest simulation from each reachable scanner image node to old states.
struct Sim {
    const Graph& g;
    const Image& im;
    int n,w;
    vector<Bits> dst,can;
    Bits* D(int s,int a){return &dst[(4*s+a)*w];}
    Bits* C(int q){return &can[q*w];}
    bool two(int s,int c){
        for(int e:g[s].out)if(e%4==machine.f0[c])
            for(int f:g[e/4].out)if(f%4==machine.f1[c]&&g[f/4].final)return true;
        return false;
    }
    int match(int q,int s,int a){
        Bits* x=C(q), *y=D(s,a);
        for(int k=0;k<w;k++)if(x[k]&y[k])return k*64+__builtin_ctzll(x[k]&y[k]);
        return -1;
    }
    bool has(int q,int s){return (C(q)[s/64]>>(s%64))&1;}
    int first(int q){
        for(int k=0;k<w;k++)if(C(q)[k])return k*64+__builtin_ctzll(C(q)[k]);
        return -1;
    }
    Sim(const Graph& G,const Image& h) :g(G),im(h),n(g.size()),w((n+63)/64),dst(4*n*w),can(im.h.size()*w) {
        for(int s=0;s<n;s++)for(int e:g[s].out)D(s,e%4)[e/4/64]|=Bits(1)<<(e/4%64);
        vector<array<bool,9>> flush(n);
        for(int s=0;s<n;s++)for(int c=0;c<9;c++)flush[s][c]=two(s,c);
        for(int q=n;q<im.h.size();q++){
            int z=im.pair[q];
            for(int s=0;s<n;s++)if(!g[z/9].final || flush[s][z%9])
                C(q)[s/64]|=Bits(1)<<(s%64);
        }
        bool change;
        do{
            change=false;
            for(int q=int(im.h.size())-1;q>=n;q--){
                if(q%128==0)budget();
                for(int k=0;k<w;k++){
                    Bits m=C(q)[k];
                    while(m){
                        int s=k*64+__builtin_ctzll(m);
                        for(int e:im.h[q].out)if(match(e/4,s,e%4)<0){
                            C(q)[k]&=~(m&-m);
                            change=true;break;
                        }
                        m&=m-1;
                    }
                }
            }
        }while(change);
    }
    bool closed() {
        for(auto [r,t]:im.need)if(!has(r,t))return false;
        return true;
    }
    // Count one witness per required match. The common converter
    // chooses its own witnesses and checks the actual evidence budget.
    int cost(){
        int m=edges(g);
        int rows=4+m,ints=machine.seedSize+1+2*n+4*m;
        for(auto& v:g)ints+=v.final;
        vector<unsigned char> used(im.h.size()*n);
        vector<pair<int,int>> todo;
        auto add=[&](int q,int s){if(!used[q*n+s]){todo.emplace_back(q,s);used[q*n+s]=1;}};
        for(auto [r,t]:im.need)add(r,t);
        for(int k=0;k<todo.size();k++){
            auto [q,s]=todo[k]; ++rows;ints+=5;
            if(rows>4096||ints>16384)return 20000;
            for(int e:im.h[q].out)add(e/4,match(e/4,s,e%4));
        }
        return ints;
    }
};

int width(Bits x){return x?64-__builtin_clzll(x):0;}
// The quick pass groups states by zero-output capacity and a profile
// of one more scanner pair. Try both direct and aligned presentations.
struct Options {bool exact; bool detailed; bool aligned;};
using Key=array<Bits,3>;
vector<Key> profiles(const Graph& g,const vector<Bits>& b,Options cfg){
    int n=g.size();
    vector<Bits> t(9*n);
    for(int k=0;k<63;k++){
        bool ch=false;
        for(int s=n-1;s>=0;s--)for(int e:g[s].out)for(int c=0;c<9;c++){
            int a=machine.bit(c,e%4);
            if(a%2)continue;
            Bits& v=t[s*9+c];
            Bits x=2*t[e/4*9+machine.step(c,e%4)]+a/2;
            if(x>v){v=min(x,Bits(1)<<62);ch=true;}
        }
        if(!ch)break;
    }
    vector<Key> out(n);
    for(int i=0;i<n;i++){
        Bits mask=0;
        for(int c=0;c<9;c++){
            Bits val=t[9*i+c];
            mask|=Bits(cfg.detailed?width(val):int(val>0))<<(6*c);
        }
        out[i]={g[i].final,cfg.exact?b[i]:Bits(width(b[i])),mask};
    }
    return out;
}
Graph expand(const Graph& g,const Image& im,Sim& sim,const vector<Key>& key,int cap,bool aligned){
    Graph h=g;
    map<Key,int> reps;
    int n=g.size();
    for(int i=aligned?3:1;i<n;i++)reps[key[i]]=i;
    Ints assigned(im.h.size(),-1);
    vector<pair<int,int>> todo;
    for(auto [q,t]:im.need)if(!sim.has(q,t))todo.emplace_back(q,t);
    for(int k=0;k<todo.size();k++){
        auto [q,s]=todo[k];
        for(int e:im.h[q].out){
            int r=e/4,a=e%4;
            if(s<n&&sim.match(r,s,a)>=0)continue;
            int& t=assigned[r];
            if(t<0){
                t=sim.first(r);
                if(aligned&&t<2){
                    t=-1;
                    for(int i=2;i<n;i++)if(sim.has(r,i)){t=i;break;}
                } else if(t==0)t=-1;
                if(t<0){
                    auto u=reps.emplace(key[r],int(h.size()));
                    if(u.second){
                        if(h.size()>=cap)return {};
                        h.emplace_back();
                        h.back().final=im.h[r].final;
                    }
                    t=u.first->second;
                    todo.emplace_back(r,t);
                }
            }
            h[s].add(4*t+a);
        }
    }
    saturate(h);
    return h;
}

Graph attempt(Options cfg,int cap){
    Graph g=cfg.aligned?aligned_start():start();
    cerr<<"profile exact="<<cfg.exact<<" detailed="<<cfg.detailed<<" aligned="<<cfg.aligned<<" ";
    for(int round=0;round<80;round++){
        budget();
        Image im(g,cfg.aligned);

        vector<Bits> b;
        if(!bounds(im.h,b)){cerr<<"unsafe\n";return {};}
        Sim sim(g,im);
        if(sim.closed()){
            Graph result=cfg.aligned?unalign(g):g;
            Image final_image(result);
            if(!bounds(final_image.h,b)){cerr<<"bound check failed\n";return {};}
            Sim verify(result,final_image);
            if(!verify.closed()){cerr<<"alignment failed\n";return {};}
            int cost=verify.cost();
            cerr<<"closed states="<<result.size()<<" edges="<<edges(result)<<" estimate="<<cost<<"\n";
            if(cost<=16384)return result;
            return {};
        }
        auto pf=profiles(im.h,b,cfg);
        Graph h=expand(g,im,sim,pf,cap,cfg.aligned);
        if(h.empty()||edges(h)>3600){cerr<<"size after "<<round<<" rounds at "<<g.size()<<" states\n";return {};}
        if(g.size()==h.size()&&edges(g)==edges(h)){cerr<<"stuck\n";return {};}
        g=std::move(h);
    }
    cerr<<"rounds\n";
    return {};
}

// Compare a quotient to its unfolded graph on finite stacks of scanners.
// A path of d zero-y edges ending in x=1 needs at least d bits of B.
// Track a violating path in the quotient to split one spurious join.
struct Probe {
    struct Step {int dest,output;};
    vector<array<Step,4>> next;
    int full;
    explicit Probe(int depth){
        int offset=0, scale=1;
        for(int k=0;k<=depth;k++){
            full=offset;
            next.resize(offset+scale);
            for(int t=0;t<scale;t++)for(int a=0;a<4;a++){
                int word=t,label=a,succ=0;
                for(int w=1;w<scale;w*=9){
                    int c=word%9;
                    succ+=w*machine.step(c,label);
                    label=machine.bit(c,label);
                    word/=9;
                }
                // Each tick drops its first symbol. Grow the stack until
                // all d scanners have consumed their own initial symbol.
                if(k<depth)next[offset+t][a]={offset+scale+succ+scale*machine.step(0,label),-1};
                else next[offset+t][a]={offset+succ,label};
            }
            offset+=scale; scale*=9;
        }
    }
    // Mode 0 compares only the worst width. Mode 1 compares each
    // quotient state and scanner stack to its reachable preimages.
    // Mode 2 also objects to newly reachable stack/block combinations.
    struct Record {int v=-1, via=0, dist=0, next=-1;};
    Ints profile;
    int measure(const Graph& g,int limit, Ints& path,const Ints* classes=nullptr,int mode=0) {
        Ints bound;
        if(classes&&mode){
            int m=classes->size();
            bound.resize(g.size()*next.size(),mode==2?-1:0);
            for(int t=full;t<next.size();t++)for(int i=0;i<m;i++){
                int& b=bound[t*g.size()+(*classes)[i]];
                b=max(b,profile[t*m+i]);
            }
        }
        int n=g.size();
        vector<Record> trace(n*next.size());
        Ints queue={0}; trace[0].v=0;
        for(int i=0;i<queue.size();i++){
            if(i%16384==0)budget();
            int u=queue[i];
            for(int e:g[u%n].out){
                auto z=next[u/n][e%4];
                int v=z.dest*n+e/4;
                if(trace[v].v<0){
                    trace[v].v=u;trace[v].via=e;
                    queue.push_back(v);
                }
            }
        }
        if(!bound.empty()&&mode==2){
            for(int u:queue)if(u/n>=full&&bound[u]<0){
                path.clear();
                for(int w=u;w;w=trace[w].v)path.push_back(trace[w].via);
                reverse(path.begin(),path.end());
                return limit+1;
            }
        }
        vector<pair<int,int>> links;
        int worst=0;
        for(int iteration=0;iteration<=limit;iteration++){
            bool change=false;
            for(int i=int(queue.size())-1;i>=0;i--){
                if(i%16384==0)budget();
                int u=queue[i];
                if(u/n<full)continue;
                for(int e:g[u%n].out){
                    auto z=next[u/n][e%4];
                    if(z.output%2)continue;
                    int v=z.dest*n+e/4;
                    int newDist=trace[v].dist?trace[v].dist+1:z.output/2;
                    if(newDist<=trace[u].dist)continue;
                    change=true;
                    auto& rec=trace[u];
                    rec.dist=newDist;
                    if(classes){
                        links.emplace_back(e,trace[v].next);
                        rec.next=int(links.size())-1;
                    }
                    worst=max(worst,newDist);
                    if(worst>limit||(!bound.empty()&&newDist>bound[u])){
                        path.clear();
                        for(int w=u;w;w=trace[w].v)path.push_back(trace[w].via);
                        reverse(path.begin(),path.end());
                        for(int k=trace[u].next;k>=0;k=links[k].second)
                            path.push_back(links[k].first);
                        return limit+1;
                    }
                }
            }
            if(!change)break;
        }
        if(!classes){
            profile.assign(trace.size(),-1);
            for(int u:queue)profile[u]=trace[u].dist;
        }
        return worst;
    }
};

Graph quotient(const Graph& raw,const Ints& color,int size){
    Graph g(size);
    for(int s=0;s<raw.size();s++){
        State& r=g[color[s]];
        r.final|=raw[s].final;
        for(int e:raw[s].out)r.add(4*color[e/4]+e%4);
    }
    return g;
}

// A path that cannot be lifted to raw eventually asks for an edge
// available only from a different member of its current block.
bool split(const Graph& raw,Ints& color,int size,const Ints& path,int mode){
    int n=raw.size();
    Ints possible(n),next(n);
    possible[0]=1;
    int block=0;
    for(int e:path){
        bool any=false;
        fill(next.begin(),next.end(),0);
        for(int i=0;i<n;i++)if(possible[i])
            for(int a:raw[i].out)if(4*color[a/4]+a%4==e){
                any=true;
                next[a/4]=1;
            }
        if(!any){
            Ints moveTo;
            for(int i=0;i<n;i++)if(color[i]==block&&i>=3){
                bool available=false;
                for(int a:raw[i].out)if(4*color[a/4]+a%4==e)available=true;
                if(mode?available:possible[i])moveTo.push_back(i);
            }
            if(moveTo.empty())return false;
            for(int i:moveTo)color[i]=size;
            return true;
        }
        block=e/4;
        next.swap(possible);
    }
    return false;
}
Graph unfolded(const Graph& g,const Image& im,Sim& sim,bool compact){
    Graph h=g;
    Ints assigned(im.h.size(),-1);
    vector<pair<int,int>> todo;
    for(auto [q,t]:im.need)if(!sim.has(q,t))todo.emplace_back(q,t);
    for(int k=0;k<todo.size();k++){
        auto [q,t]=todo[k];
        for(int e:im.h[q].out){
            int r=e/4;
            if(t<g.size()&&sim.match(r,t,e%4)>=0)continue;
            int& b=assigned[r];
            if(b<0){
                if(compact)b=sim.first(r);
                if(b<=0){
                    b=int(h.size());
                    h.emplace_back();
                    h.back().final=im.h[r].final;
                    todo.emplace_back(r,b);
                }
            }
            h[t].add(4*b+e%4);
        }
    }
    saturate(h);
    return h;
}

Graph guided(int depth,int side,bool compact,bool keep,int mode){
    vector<Probe> monitors;
    for(int k=0;k<=depth;k++)monitors.emplace_back(k);
    Graph g=start();
    int splits=0,bestWidth=0;
    cerr<<"probe d="<<depth<<" side="<<side<<" compact="<<compact<<" keep="<<keep<<" mode="<<mode<<" ";
    for(int round=0;round<48;round++){
        budget();
        Image im(g);
        vector<Bits> b;
        if(!bounds(im.h,b)){cerr<<"bounds\n";return {};}
        Sim sim(g,im);
        if(sim.closed()){
            int cost=sim.cost();
            cerr<<"closed n="<<g.size()<<" m="<<edges(g)<<" estimate="<<cost<<"\n";
            if(cost<=16384)return g;
            return {};
        }
        Graph raw=unfolded(g,im,sim,compact);
        if(!bounds(raw,b)){
            cerr<<"unsafe unfolding\n";
            return {};
        }
        bestWidth=width(*max_element(b.begin(),b.end()));
        Ints test, bound;
        for(auto& mon:monitors){
            if(mon.next.size()*raw.size()>1400000)break;
            int gap=mon.measure(raw,62,test);
            if(gap>62)break;
            bound.push_back(gap);
        }
        Ints color(raw.size());
        int size=keep?int(g.size()):3;
        for(int i=0;i<size;i++)color[i]=i;
        map<pair<int,bool>,int> keys;
        for(int i=size;i<raw.size();i++){
            auto pos=keys.emplace(make_pair(width(b[i]),raw[i].final),size);
            if(pos.second)size++;
            color[i]=pos.first->second;
        }
        Graph h;
        for(;;){
            h=quotient(raw,color,size);
            bool valid=true;
            for(int j=0;j<bound.size();j++){
                if(monitors[j].measure(h,bound[j],test,&color,mode)<=bound[j])continue;
                if(!split(raw,color,size,test,side)){cerr<<"stalled split\n";return {};}
                valid=false;size++;splits++;
                break;
            }
            if(valid)break;
            if(size>290)break;
        }
        if(size>290||edges(h)>2400||bestWidth>=61){
            cerr<<"size/width limit round="<<round+1<<" states="<<h.size()<<" edges="<<edges(h)
                <<" width="<<bestWidth<<" splits="<<splits<<"\n";
            return {};
        }

        saturate(h);
        g=std::move(h);
    }
    cerr<<"rounds\n";return {};
}

// Keep older quotient maps as well. A bad path may lift through one
// quotient, but originate in a join several image rounds earlier.
struct Layer {
    int old,count;
    Graph raw;
    Ints from,color;
    Layer(Image& im,const vector<Bits>& b,bool cumulative):
        old(im.n),count(cumulative?im.n:3),raw(std::move(im.h)),
        from(std::move(im.pair)),color(raw.size()) {
        for(auto [q,t]:im.need)for(int e:raw[q].out)raw[t].add(e);
        saturate(raw);
        map<pair<int,bool>,int> labels;
        for(int i=0;i<count;i++)color[i]=i;
        for(int i=count;i<raw.size();i++){
            auto z=labels.emplace(make_pair(width(b[i]),raw[i].final),count);
            if(z.second)count++;
            color[i]=z.first->second;
        }
    }
    // For a word that has no lift even after erasing the quotient
    // states, split by a whole prefix or suffix language. If another
    // lift exists, carry that path back instead.
    bool isolate(const Ints& path,bool suffix, Ints& lifted){
        int n=raw.size(),len=path.size();
        if(1LL*len*n>3000000){lifted.clear();return false;}
        vector<Ints> pre(len,Ints(n,-1));
        Ints possible(n),future(n);
        possible[0]=1;
        int first=-1,end=-1;
        for(int k=0;k<len;k++){
            end=-1;
            bool meets=false;
            fill(future.begin(),future.end(),0);
            for(int s=0;s<n;s++)if(possible[s])for(int e:raw[s].out)if(e%4==path[k]%4){
                end=e/4;
                pre[k][end]=s;
                future[end]=1;
                meets|=color[end]==path[k]/4;
            }
            if(!meets&&first<0)first=k;
            if(end<0)break;
            possible.swap(future);
        }
        if(end>=0){
            lifted.resize(len);
            for(int k=len-1;k>=0;k--){
                lifted[k]=4*end+path[k]%4;
                end=pre[k][end];
            }
            return false;
        }
        if(!suffix){
            if(first<1)return false;
            int c=path[first-1]/4;
            for(int i=0;i<n;i++)if(color[i]==c&&pre[first-1][i]>=0)color[i]=count;
            return true;
        }
        fill(possible.begin(),possible.end(),1);
        for(int k=len-1;k>=0;k--){
            bool hit=false;
            int c=k?path[k-1]/4:0;
            fill(future.begin(),future.end(),0);
            for(int s=0;s<n;s++)for(int e:raw[s].out)if(e%4==path[k]%4&&possible[e/4]){
                future[s]=1;
                hit|=color[s]==c;
            }
            if(!hit){
                int t=path[k]/4;
                for(int s=0;s<n;s++)if(color[s]==t&&possible[s])color[s]=count;
                return true;
            }
            future.swap(possible);
        }
        return false;
    }
    // Recover a path before the synchronous image. One first input
    // symbol was discarded. Every subsequent arc fixes the next
    // source state and both next scanner states.
    bool rewind(const Ints& lifted,Ints& path)const{
        if(lifted.empty())return false;
        if(lifted[0]/4<old){
            path=lifted;
            return true;
        }
        for(int first:raw[0].out)if(first/4<old){
            int s=first/4, c=machine.step(0,first%4);
            path.assign(1,first);
            for(int e:lifted){
                int z=from[e/4];
                bool ok=false;
                for(int a:raw[s].out)if(a/4==z/9 &&
                        machine.step(c,a%4)==z%9 && machine.bit(c,a%4)==e%4){
                    path.push_back(a); s=z/9;c=z%9;ok=true;break;
                }
                if(!ok)break;
            }
            if(path.size()==1+lifted.size())return true;
        }
        return false;
    }
};
// A violating path stays bad under any change of state names. Its
// preimages are bad too, for the same width threshold. Keep a bounded
// cache of short words to avoid reintroducing a previously exposed join.
struct Lessons {
    vector<Ints> words;
    vector<int> failed;
    int tag=0;
    void learn(const Ints& path){
        if(path.size()>160||path.empty())return;
        Ints w=path;
        for(int& e:w)e%=4;
        if(find(words.begin(),words.end(),w)!=words.end())return;
        if(words.size()>=96)words.erase(words.begin());
        words.push_back(std::move(w));
    }
    bool follow(const Graph& g,const Ints& word,int pos,int s,Ints& path){
        if(pos==word.size())return true;
        int& skip=failed[pos*g.size()+s];
        if(skip==tag)return false;
        for(int e:g[s].out)if(e%4==word[pos]){
            path.push_back(e);
            if(follow(g,word,pos+1,e/4,path))return true;
            path.pop_back();
        }
        skip=tag;
        return false;
    }
    bool findBad(const Graph& g,Ints& path){
        failed.resize(g.size()*160);
        path.clear();
        for(auto it=words.rbegin();it!=words.rend();it++){
            ++tag;
            if(follow(g,*it,0,0,path))return true;
        }
        return false;
    }
};
Graph backtrack(int threshold,int side,bool cumulative,int maxSplits) {
    Graph g=start();
    vector<Layer> layers;
    Probe probe(0);
    Lessons lessons;
    int high=0,refined=0,unrolled=0;
    const char* reason="split limit";
    cerr<<"trace width="<<threshold<<" side="<<side<<" keep="<<cumulative<<" ";
    while(refined<maxSplits){
        budget();
        high=max(high,int(layers.size()));
        if(g.size()>260||edges(g)>2600){reason="graph limit";break;}
        Ints path,unused,lifted;
        if(probe.measure(g,threshold,path,&unused)>threshold||lessons.findBad(g,path)){
            bool changed=false;
            while(!layers.empty()){
                Layer& l=layers.back();
                lessons.learn(path);
                if(l.isolate(path,side,lifted)){
                    ++l.count;
                    ++refined;
                    g=quotient(l.raw,l.color,l.count);
                    changed=true;
                    break;
                }
                if(!l.rewind(lifted,path)){reason="missing preimage";break;}
                layers.pop_back();
            }
            if(!changed){
                if(layers.empty())reason="threshold too small";
                break;
            }
            continue;
        }
        Image im(g);
        vector<Bits> b;
        if(!bounds(im.h,b)){reason="bounds";break;}
        Sim sim(g,im);
        if(sim.closed()){
            int cost=sim.cost();
            cerr<<"closed n="<<g.size()<<" m="<<edges(g)<<" estimate="<<cost<<"\n";
            if(cost<=16384)return g;
            return {};
        }
        if(layers.size()>=48){reason="round limit";break;}
        layers.emplace_back(im,b,cumulative);
        auto& l=layers.back();
        g=quotient(l.raw,l.color,l.count);
        unrolled++;
    }
    cerr<<reason<<" depth="<<high<<" words="<<lessons.words.size()<<" expansions="<<unrolled<<" splits="<<refined<<"\n";
    return {};
}
Graph search(){
    for(Options cfg: {Options{true,false,false},Options{false,true,true}}){
        Graph g=attempt(cfg,230);
        if(!g.empty())return g;
    }
    for(int mode:{0,1,2}){
        Graph g=guided(1,1,false,false,mode);
        if(!g.empty())return g;
    }
    for(int w:{16,24,40})for(int side:{1,0}){
        Graph g=backtrack(w,side,false,1400);
        if(!g.empty())return g;
    }
    for(int mode:{0,1,2}){
        Graph g=guided(2,0,true,false,mode);
        if(!g.empty())return g;
    }
    Graph pinned=backtrack(24,1,true,1200);
    if(!pinned.empty())return pinned;
    for(int mode:{1,2}){
        Graph g=guided(3,1,false,mode==2,mode);
        if(!g.empty())return g;
    }
    return {};
}
int main(int argc,char**argv){
    until=Time::now()+chrono::seconds(24);
    if(argc>1&&machine.read(stoi(argv[1]))){
        try {
            Graph g=search();
            if(!g.empty()){emit(g);return 0;}
        }catch(Limit&){cerr<<"budget\n";}
    }
    cout<<"NONE\n";
    return 0;
}
