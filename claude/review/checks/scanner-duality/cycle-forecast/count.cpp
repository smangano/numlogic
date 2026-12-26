// Same exact count as neck.cpp, depth first over necklaces of the top row, any lap p <= 62, 4 threads, little memory.
// Prints level sizes / 2^p, expected cycles, and every node with the bottom condition whose lap is new (true cycle points up to rotation).
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef uint64_t L; int p; L m; mutex mx;
static inline L rot(L x,int g){return g?(((x>>g)|(x<<(p-g)))&m):x;}
struct Acc{ vector<double> lev=vector<double>(5000,0); double T=0; map<int,double> hit; vector<pair<int,L>> found; double nodes=0; };
int lap(L x){ for(int g=1;g<=p;g++) if(p%g==0&&rot(x,g)==x) return g; return p; }
double limit;
void run(L u0,int orb,Acc&A){ struct N{L u,v;int d;}; static thread_local vector<N> st; st.clear(); st.push_back({u0,0,1});
  while(!st.empty()){ N q=st.back(); st.pop_back(); A.lev[q.d]+=orb; A.nodes++; L u=q.u; if(rot(u,1)==q.v){ int g=lap(u); A.hit[g]+=orb; if(g==p) A.found.push_back({q.d,u}); }
    L s=rot(u,1)^q.v,one=rot(s,p-1),need=one|(s&~u),zero=rot(~s&m&u,p-1); if(need&zero) continue; L nn=~s&~u&m; if(nn&need&rot(need,1)) continue; L fr=m&~need&~zero; fr&=~(nn&rot(need,1)); fr&=~rot(nn&need,p-1);
    size_t b=st.size(); st.push_back({need,u,q.d+1}); for(L x=fr;x;x&=x-1){ int t=__builtin_ctzll(x),pr=(t+p-1)%p,ne=(t+1)%p; size_t e=st.size(); for(size_t k=b;k<e;k++){ L w=st[k].u; if(((nn>>pr&1)&&(w>>pr&1))||((nn>>t&1)&&(w>>ne&1))) continue; st.push_back({w|(1ull<<t),u,q.d+1}); } } } }
int main(int c,char**a){ p=atoi(a[1]); m=(1ull<<p)-1; double secs=c>2?atof(a[2]):1e9; auto t0=chrono::steady_clock::now();
  vector<pair<L,int>> R; // necklaces with no two adjacent ones (Fredricksen-Kessler-Maiorana with pruning)
  { vector<int> w(p+1,0); function<void(int,int)> gen=[&](int t,int q){ if(t>p){ if(p%q==0){ if(w[1]&&w[p]) return; L x=0; for(int i=1;i<=p;i++) if(w[i]) x|=1ull<<(i-1); if(x) R.push_back({x,q}); } return; } int z=w[t-q]; for(int j=z;j<2;j++){ if(j&&t>1&&w[t-1]) continue; w[t]=j; gen(t+1,j==z?q:t); } w[t]=0; }; gen(1,1); }
  mt19937_64 g(1); shuffle(R.begin(),R.end(),g); atomic<size_t> nx(0); atomic<bool> stop(false); vector<Acc> A(4); vector<thread> th;
  for(int id=0;id<4;id++) th.emplace_back([&,id]{ for(size_t i;(i=nx++)<R.size();){ if(stop){ nx--; break;} run(R[i].first,R[i].second,A[id]); if((i&1023)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>secs) stop=true; } });
  for(auto&t:th) t.join(); size_t done=min((size_t)nx,R.size()); double T=1,nodes=0; map<int,double> H; int last=0; vector<pair<int,L>> F; for(auto&x:A){ for(int d=1;d<5000;d++) if(x.lev[d]){ T+=x.lev[d]; last=max(last,d);} for(auto&h:x.hit) H[h.first]+=h.second; F.insert(F.end(),x.found.begin(),x.found.end()); nodes+=x.nodes; }
  printf("lap %d: tops %zu of %zu done, nodes %.4g, levels %d, T/2^p %.5g, expected cycles %.4g; true points by lap:",p,done,R.size(),nodes,last,T/pow(2,p),T/pow(2,p)/p); for(auto&h:H) printf(" %d:%.0f",h.first,h.second); puts(""); for(auto&f:F) printf("   new cycle point: rows %d, parity word %llx\n",f.first,(unsigned long long)f.second); }
