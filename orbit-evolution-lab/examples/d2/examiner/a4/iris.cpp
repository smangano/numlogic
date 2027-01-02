// Iris. C++17. Expand the lag relation into candidate transition pools,
// then try to build a sparse closed subgraph alongside its simulation.
// All sizing and scoring in the search are heuristic. The external
// converter and frozen A4 rule remain the authority on returned graphs.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
using VI=vector<int>;
using U=uint64_t;
using Clock=chrono::steady_clock;
const auto started=Clock::now();
bool stopped(){return Clock::now()-started>chrono::seconds(26);}

struct Cell {
  int to,bit;
};
Cell step[3][2], pairStep[9][4];
int flushes[3], flushLabel[9][2],stable=-1;
void decode(int code){
  for(auto&r:step)for(Cell&e:r){e={code%6/2,code%2};code/=6;}
  for(int p=0;p<3;p++){
    auto a=step[p][0];
    flushes[p]=a.bit+2*step[a.to][0].bit;
    if(a.to==p && a.bit==0)stable=p;
  }
  for(int k=0;k<9;k++){
    for(int j=0;j<2;j++)
      flushLabel[k][j]=2*((flushes[k/3]>>j)&1)+((flushes[k%3]>>j)&1);
    for(int a=0;a<4;a++){
      auto p=step[k/3][a/2],r=step[k%3][a%2];
      pairStep[k][a]={p.to*3+r.to,2*p.bit+r.bit};
    }
  }
}
struct State {
  bool final=false;
  VI arc; // 4 * destination + paired bit label
  void add(int a,int t){arc.push_back(4*t+a);}
  void canon(){
    sort(arc.begin(),arc.end());
    arc.erase(unique(arc.begin(),arc.end()),arc.end());
  }
};
using G=vector<State>;
G initial(){
  G g(3);g[1].final=true;
  for(int a=0;a<4;a++){
    g[0].add(a,1+a%2);
    g[1+a/2].add(a,1+a%2);
  }
  for(auto&s:g)s.canon();
  return g;
}
int edges(const G&g){
  int m=0;for(auto&s:g)m+=int(s.arc.size());return m;
}
void emit(const G&g){
  VI f;
  for(int s=0;s<int(g.size());s++)if(g[s].final)f.push_back(s);
  cout<<g.size()<<' '<<f.size()<<' '<<edges(g);
  for(int i:f)cout<<' '<<i;
  for(int s=0;s<int(g.size());s++)for(int e:g[s].arc)
    cout<<' '<<s<<' '<<e/2%2<<' '<<e%2<<' '<<e/4;
  cout<<'\n';
}

// Map reachable scanner products to new vertices. A first edge is
// consumed silently. Start successors contribute arcs to vertex zero.
struct Image {
  int n;
  G h;
  VI id,products,roots;
  explicit Image(const G&g):n(g.size()),h(g),id(n*9,-1){
    auto get=[&](int v){
      if(id[v]<0){
        id[v]=h.size();products.push_back(v);
        h.emplace_back();
      }
      return id[v];
    };
    for(int e:g[0].arc){
      int a=get(9*(e/4)+pairStep[0][e%4].to);
      roots.push_back(a);
    }
    sort(roots.begin(),roots.end());
    roots.erase(unique(roots.begin(),roots.end()),roots.end());
    for(int i=n;i<int(h.size());i++){
      int v=products[i-n],s=v/9,k=v%9;
      h[i].final=g[s].final&&flushes[k/3]==0&&flushes[k%3]==0;
      for(int e:g[s].arc){
        auto o=pairStep[k][e%4];
        int u=get(9*(e/4)+o.to);
        h[i].add(o.bit,u);
      }
      h[i].canon();
    }
  }
  void combine(){
    for(int s:roots)for(int e:h[s].arc)h[0].arc.push_back(e);
    h[0].canon();
  }
  // Greatest forward simulation with the actual two-symbol flush condition.
  bool passes(const G&g,int&used)const{
    if(n>540 || edges(g)>3200)return false;
    vector<array<VI,4>> dest(n);
    for(int s=0;s<n;s++)for(int e:g[s].arc)dest[s][e%4].push_back(e/4);
    vector<array<bool,9>> ok(n);
    for(int t=0;t<n;t++)for(int k=0;k<9;k++){
      ok[t][k]=false;
      for(int u:dest[t][flushLabel[k][0]])for(int v:dest[u][flushLabel[k][1]])
        if(g[v].final)ok[t][k]=true;
    }
    vector<VI> can(h.size(),VI(n));
    for(int i=n;i<int(h.size());i++){
      int v=products[i-n];
      for(int t=0;t<n;t++)can[i][t]=!g[v/9].final||ok[t][v%9];
    }
    bool changed=true;
    while(changed){
      changed=false;
      for(int i=int(h.size())-1;i>=n;i--)for(int t=0;t<n;t++)if(can[i][t]){
        for(int e:h[i].arc){
          bool good=false;
          for(int u:dest[t][e%4])if(can[e/4][u]){good=true;break;}
          if(!good){can[i][t]=0;changed=true;break;}
        }
      }
      for(int s:roots)if(!can[s][0])return false;
      if(stopped())return false;
    }
    vector<VI> seen(h.size(),VI(n));
    vector<pair<int,int>> q;
    auto add=[&](int i,int t){
      if(!seen[i][t]){seen[i][t]=1;q.emplace_back(i,t);}
    };
    for(int i:roots)add(i,0);
    for(int l=0;l<int(q.size());l++){
      auto [i,t]=q[l];
      for(int e:h[i].arc){
        int best=-1;
        for(int u:dest[t][e%4])if(can[e/4][u]){
          if(seen[e/4][u]){best=u;break;}
          if(best<0)best=u;
        }
        if(best<0)return false;
        add(e/4,best);
      }
    }
    used=q.size();return true;
  }
};

// Zero-column profile, indexed by an optional composition of x scanners.
// Entry 0 is the actual least x bound along y-zero arcs. Other entries
// help choose merges only. They scan x before measuring its bound.
struct Power {
  int base,count;
  vector<array<Cell,2>> tr;
  explicit Power(int d){
    count=1;base=0;
    tr.push_back({Cell{0,0},Cell{0,1}});
    for(int i=1;i<=d;i++){
      int first=base; base=tr.size();
      for(int a=0;a<count;a++){
        for(int p=0;p<3;p++){
          array<Cell,2> r;
          for(int b=0;b<2;b++){
            Cell x=tr[first+a][b],y=step[p][x.bit];
            r[b]={base+3*(x.to-first)+y.to,y.bit};
          }
          tr.push_back(r);
        }
      }
      count*=3;
    }
  }
};
int width(U x){return x?64-__builtin_clzll(x):0;}
using Profile=vector<vector<U>>;
bool costs(const G&g,const Power&P,Profile&cost,int depthCap){
  cost.assign(g.size(),vector<U>(P.tr.size()));
  for(int round=0;round<=depthCap;round++){
    bool changed=false;
    for(int i=int(g.size())-1;i>=0;i--){
      auto&z=cost[i];
      for(int e:g[i].arc)if(e%2==0){
        auto&w=cost[e/4];
        for(int k=0;k<int(P.tr.size());k++){
          Cell c=P.tr[k][e/2%2];
          U y=2*w[c.to]+c.bit;
          if(y>z[k]){
            if(y>=(U(1)<<depthCap))return false;
            z[k]=y;
            changed=true;
          }
        }
      }
    }
    if(!changed)return true;
  }
  return false;
}

struct Hash {
  size_t operator()(const VI&a)const {
    size_t z=123;
    for(int x:a)z=1000003*z+unsigned(x);
    return z;
  }
};
G quotient(const G&g,const VI&eq,int n){
  G out(n);
  for(int i=0;i<int(g.size());i++){
    if(eq[i]<0)continue;
    auto&t=out[eq[i]];
    t.final|=g[i].final;
    for(int e:g[i].arc)t.add(e%4,eq[e/4]);
  }
  for(auto&s:out)s.canon();
  return out;
}
struct Param {
  int depth,context;
};
// Context 1 keeps every possible pair of incoming scanner states.
// Context 3 retains the x scanner when y is in a zero-output self-loop.
// Context 0 uses just reachability.
VI prefixMask(const G&g,int style){
  VI mask(g.size()),q;
  auto add=[&](int s,int k){
    if(!(mask[s]>>k&1)){mask[s]|=1<<k;q.push_back(s*9+k);}
  };
  add(0,0);
  for(int i=0;i<int(q.size());i++){
    int s=q[i]/9,k=q[i]%9;
    for(int e:g[s].arc)add(e/4,pairStep[k][e%4].to);
  }
  if(style==3){
    for(int&v:mask){
      int a=0;
      for(int k=0;k<9;k++)if(v>>k&1){
        if(k%3==stable)a|=1<<(k/3);
      }
      if(v)v=a+1;
    }
  }
  return mask;
}
struct Layer {
  G g;
  Image img;
  VI eq;
  int num=0;
  explicit Layer(G&&x):g(std::move(x)),img(g){img.combine();}
  bool seed(Param p){
    const G&h=img.h;
    Profile b;
    if(!costs(h,Power(p.depth),b,56))return false;
    VI mask=prefixMask(h,p.context);
    eq.assign(h.size(),-1);
    unordered_map<VI,int,Hash> tab;
    for(int s=0;s<int(h.size());s++)if(mask[s]){
      VI key{int(h[s].final),s<3?s+1:0,p.context?mask[s]:0};
      for(U x:b[s]){
        int w=width(x);key.push_back(w);
      }
      eq[s]=tab.emplace(key,int(tab.size())).first->second;
    }
    num=tab.size();
    return true;
  }
};

// Every change to a finished candidate is checked again, including
// zero-column boundedness. Keep 0/1/2 and their mandated arcs fixed.
G reachable(const G&g){
  VI id(g.size(),-1),q{0};id[0]=0;
  for(int i=0;i<int(q.size());i++)for(int e:g[q[i]].arc)if(id[e/4]<0){
    id[e/4]=1;q.push_back(e/4);
  }
  int n=0;for(int&v:id)if(v>=0)v=n++;
  return quotient(g,id,n);
}
int score(const G&g){
  Profile b;
  if(!costs(g,Power(0),b,60))return -1;
  int w=0;
  if(!Image(g).passes(g,w))return -1;
  int m=edges(g),n=g.size(),f=0;
  for(auto&s:g)f+=s.final;
  // The parent chooses witnesses independently. Include a few spare
  // header cells here for the orbit of zero.
  if(m+w>4092 || 4*m+5*w+2*n+f+16>16384)return -1;
  return 4*m+5*w+2*n+f;
}
bool emitReduced(G g){
  int best=score(g);
  if(best<0)return false;
  int attempts=0;
  while(!stopped() && attempts<3000){
    bool changed=false;
    for(int i=int(g.size())-1;i>=0&&!changed&&!stopped();i--){
      for(int j=int(g[i].arc.size())-1;j>=0&&!stopped();j--){
        int e=g[i].arc[j];
        if((i==0||i==1+e/2%2) && e/4==1+e%2)continue;
        G trial=g;
        trial[i].arc.erase(trial[i].arc.begin()+j);
        trial=reachable(trial);
        attempts++;
        int z=score(trial);
        if(z>=0&&z<best){g=std::move(trial);best=z;changed=true;break;}
      }
    }
    if(changed)continue;
    for(int i=int(g.size())-1;i>=3&&!changed&&!stopped();i--){
      for(int j=1;j<i&&!stopped();j++){
        VI id(g.size());
        for(int v=0;v<int(g.size());v++)id[v]=(v==i?j:v-(v>i));
        G trial=quotient(g,id,g.size()-1);
        attempts++;
        int z=score(trial);
        if(z>=0&&z<best){g=std::move(trial);best=z;changed=true;break;}
      }
    }
    if(!changed)break;
  }
  cerr<<"candidate "<<g.size()<<" states, "<<edges(g)<<" edges, estimated payload "<<best<<" + seed header\n";
  emit(g);return true;
}
// Search a subgraph of a capped template. Grow the edge set and a
// sufficient simulation together, notifying old rows about new edges.
struct Sparse {
  const G&h;
  int n;
  vector<array<VI,4>> next;
  vector<array<array<int,2>,9>> flush;
  VI rank;
  vector<unsigned char> penalty,allowed;
  int blocked=0;
  unsigned seed=777; // Reproducible tie choices across restarts.
  unsigned randomStep(){seed=seed*1664525u+1013904223u;return seed>>16;}
  explicit Sparse(const G&tmpl):h(tmpl),n(h.size()),next(n),flush(n),rank(n),penalty(9*n*n){
    Profile b;
    if(costs(h,Power(0),b,60))for(int i=0;i<n;i++)rank[i]=width(b[i][0]);
    for(int i=0;i<n;i++)for(int e:h[i].arc)next[i][e%4].push_back(e/4);
    for(int i=0;i<n;i++)for(int k=0;k<9;k++){
      auto&f=flush[i][k];f={-1,-1};
      for(int u:next[i][flushLabel[k][0]]){
        for(int t:next[u][flushLabel[k][1]])if(h[t].final){f={u,t};break;}
        if(f[0]>=0)break;
      }
    }
    // Optimistic pruning for sparse construction. The two mandatory
    // source vertices have known outgoing obligations. The remaining
    // vertices acquire obligations only as edges are selected.
    allowed.assign(9*n*n,1);
    for(int s=1;s<n;s++)if(h[s].final)for(int k=0;k<9;k++)for(int t=0;t<n;t++)
      allowed[row(s,k,t)]=flush[t][k][0]>=0;
    bool changed=true;
    while(changed){
      changed=false;
      for(int s:{1,2})for(int k=0;k<9;k++)for(int t=0;t<n;t++)if(allowed[row(s,k,t)]){
        for(int j=0;j<2;j++)if(!canMatch(row(s,k,t),4*(j+1)+2*(s-1)+j)){
          allowed[row(s,k,t)]=0;changed=true;break;
        }
      }
    }
  }
  bool canMatch(int r,int e)const{
    Cell c=pairStep[r/n%9][e%4];
    for(int t:next[r%n][c.bit])if(allowed[row(e/4,c.to,t)])return true;
    return false;
  }
  int row(int s,int k,int t)const{return (9*s+k)*n+t;}
  bool grow(int pass){
    G g(n);for(int i=0;i<n;i++)g[i].final=h[i].final;
    vector<VI> rows(n);
    vector<pair<int,int>> todo;
    int wcount=0,mcount=0;
    // Queue each newly required (simulation row, source edge) pair.
    // Row -1 stands for a newly discovered root obligation.
    auto edge=[&](int s,int a,int t){
      int e=4*t+a;
      VI&v=g[s].arc;
      if(find(v.begin(),v.end(),e)!=v.end())return;
      v.push_back(e);mcount++;
      if(s==0)todo.emplace_back(-1,e);
      for(int r:rows[s])todo.emplace_back(r,e);
    };
    auto known=[&](int s,int r){return find(rows[s].begin(),rows[s].end(),r)!=rows[s].end();};
    auto add=[&](int s,int k,int t){
      int r=row(s,k,t);
      if(known(s,r))return true;
      if(!allowed[r])return false;
      rows[s].push_back(r);wcount++;
      for(int e:g[s].arc)todo.emplace_back(r,e);
      if(g[s].final){
        auto f=flush[t][k];edge(t,flushLabel[k][0],f[0]);edge(f[0],flushLabel[k][1],f[1]);
      }
      return true;
    };
    for(int a=0;a<4;a++){edge(0,a,1+a%2);edge(1+a/2,a,1+a%2);}
    for(int i=0;i<int(todo.size());i++){
      if(mcount*4+wcount*5>16000||todo.size()>65000)return false;
      if(!(i%256)&&stopped())return false;
      auto [r,e]=todo[i];int s=e/4;
      if(r<0){if(!add(s,pairStep[0][e%4].to,0))return false;continue;}
      Cell y=pairStep[r/n%9][e%4];int t=r%n,k=y.to,a=y.bit;
      int best=-1,value=-1000000;
      for(int u:next[t][a]){
        if(!allowed[row(s,k,u)])continue;
        if(!t&&!allowed[row(u,pairStep[0][a].to,0)])continue;
        bool feasible=true;
        for(int z:rows[t])if(!canMatch(z,4*u+a)){feasible=false;break;}
        if(!feasible)continue;
        bool old=known(s,row(s,k,u));
        bool selected=find(g[t].arc.begin(),g[t].arc.end(),4*u+a)!=g[t].arc.end();
        if(old&&selected){best=u;break;}
        int v=(old?300:0)+(selected?150:0)-12*penalty[row(s,k,u)];
        if(pass%3==0)v-=8*abs(rank[s]-rank[u]);
        if(pass%3==1)v+=6*rank[u];
        if(u==s)v+=12;
        bool ok=true;
        for(int d:g[s].arc){
          auto c=pairStep[k][d%4];
          if(!canMatch(row(s,k,u),d)){ok=false;break;}
          for(int z:g[u].arc)if(z%4==c.bit){v+=5;break;}
        }
        if(!ok)continue;
        v+=randomStep()%(pass%4==0?25:130);
        if(v>value){value=v;best=u;}
      }
      if(best<0){
        blocked++;
        if(penalty[r]<255)penalty[r]++;
        return false;
      }
      edge(t,a,best);
      if(!add(s,k,best))return false;
    }
    for(auto&s:g)s.canon();
    return emitReduced(reachable(g));
  }
};

// The template may violate simulation. First try selecting a subgraph,
// then (on small templates) offer every potential-compatible edge.
bool tryPool(G&g){
  for(int broad=0;broad<2&&!stopped();broad++){
    if(broad){
      if(g.size()>39)break;
      Profile b;
      if(!costs(g,Power(0),b,60))break;
      for(int s=0;s<int(g.size());s++){
        for(int a=0;a<4;a++)for(int u=1;u<int(g.size());u++)
          if(a%2||2*b[u][0]+a/2<=b[s][0])g[s].add(a,u);
        g[s].canon();
      }
    }
    Sparse sp(g);
    int trials=0;
    int limit=broad?450:4000;
    for(;trials<limit&&!stopped();trials++)if(sp.grow(trials))return true;
    cerr<<(broad?" broad":" image")<<" unmatched "<<sp.blocked<<"/"<<trials;
    if(trials>sp.blocked)cerr<<" other stops "<<trials-sp.blocked;
  }
  cerr<<" no closed subgraph found\n";
  return false;
}

// Keep both old and new states, trimming excessive image arcs. This
// limits the template only. It is never an acceptance test.
bool sweep(Param p,int cap){
  G g=initial();
  cerr<<"cap "<<cap<<" ctx "<<p.context<<" power "<<p.depth;
  for(int j=0;j<56;j++){
    if(stopped()){cerr<<" time limit\n";return false;}
    if(g.size()>530||edges(g)>3000){cerr<<" search size limit\n";return false;}
    Layer l(std::move(g));
    int used=0;
    if(l.img.passes(l.g,used)){
      cerr<<" full simulation with "<<used<<" rows\n";
      return emitReduced(l.g);
    }
    if(!l.seed(p)){cerr<<" scan profile exceeded limit\n";return false;}
    Profile b;
    if(!costs(l.img.h,Power(0),b,60)){cerr<<" unbounded or oversized potential\n";return false;}
    auto&h=l.img.h;
    for(int s=0;s<int(h.size());s++){
      VI kept;
      for(int e:h[s].arc){
        bool mandatory=(s==0||s==1+e/2%2)&&e/4==1+e%2;
        if(mandatory||(width(b[e/4][0])<=cap && (e%2||width(2*b[e/4][0]+e/2%2)<=cap)))
          kept.push_back(e);
      }
      h[s].arc=std::move(kept);
    }
    g=reachable(quotient(h,l.eq,l.num));
    bool same=g.size()==l.g.size();
    for(int i=0;same&&i<int(g.size());i++)
      same=g[i].arc==l.g[i].arc&&g[i].final==l.g[i].final;
    if(same){
      cerr<<" stationary round "<<j+1<<" n "<<g.size()<<" m "<<edges(g);
      return tryPool(g);
    }
  }
  if(g.size()>530||edges(g)>3000){cerr<<" round and size limits\n";return false;}
  cerr<<" round limit, using last pool n "<<g.size()<<" m "<<edges(g);
  return tryPool(g);
}
int main(int argc,char**argv){
  if(argc<2)return 0;
  decode(atoi(argv[1]));
  for(int cap:{16,22,32})for(int c:{1,0,3})for(int d:{0,1}){
    if(stopped()){cerr<<"time guard\n";cout<<"NONE\n";return 0;}
    if(sweep({d,c},cap))return 0;
  }
  cout<<"NONE\n";return 0;
}
