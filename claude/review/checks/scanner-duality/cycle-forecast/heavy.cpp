// Find the largest repeating tops at lap p (screen with cap1), then count each of them up to cap2, one thread per top.
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef uint64_t L; int p; L m;
static inline L rot(L x,int g){return g?(((x>>g)|(x<<(p-g)))&m):x;}
static double subtree(L u0,double cap,bool&capped,int&depth){ struct N{L u,v;int d;}; vector<N> st{{u0,0,1}}; double n=0; capped=false; depth=0;
  while(!st.empty()){ N q=st.back(); st.pop_back(); if(++n>cap){capped=true;return n;} depth=max(depth,q.d); L u=q.u,s=rot(u,1)^q.v,one=rot(s,p-1),need=one|(s&~u),zero=rot(~s&m&u,p-1); if(need&zero) continue; L nn=~s&~u&m; if(nn&need&rot(need,1)) continue; L fr=m&~need&~zero; fr&=~(nn&rot(need,1)); fr&=~rot(nn&need,p-1);
    size_t b=st.size(); st.push_back({need,u,q.d+1}); for(L x=fr;x;x&=x-1){ int t=__builtin_ctzll(x),pr=(t+p-1)%p,ne=(t+1)%p; size_t e=st.size(); for(size_t k=b;k<e;k++){ L w=st[k].u; if(((nn>>pr&1)&&(w>>pr&1))||((nn>>t&1)&&(w>>ne&1))) continue; st.push_back({w|(1ull<<t),u,q.d+1}); } } }
  return n; }
static vector<L> necklaces(int n){ vector<L> out; vector<int> w(n+1,0); function<void(int,int)> gen=[&](int t,int q){ if(t>n){ if(q==n){ if(w[1]&&w[n]) return; L x=0; for(int i=1;i<=n;i++) if(w[i]) x|=1ull<<(i-1); if(x) out.push_back(x);} return; } int z=w[t-q]; for(int j=z;j<2;j++){ if(j&&t>1&&w[t-1]) continue; w[t]=j; gen(t+1,j==z?q:t);} w[t]=0; }; gen(1,1); return out; }
int main(int c,char**a){ p=atoi(a[1]); m=(1ull<<p)-1; double cap1=atof(a[2]),cap2=atof(a[3]); int keep=atoi(a[4]); int skip=c>5?atoi(a[5]):0;
  vector<pair<L,int>> NP; for(int q=2;q<p;q++) if(p%q==0) for(L x:necklaces(q)){ L X=0; for(int k=0;k<p;k+=q) X|=x<<k; NP.push_back({X,q}); }
  vector<tuple<double,L,int>> big; mutex mx; atomic<size_t> nx(0); vector<thread> th; double tot=0;
  for(int id=0;id<4;id++) th.emplace_back([&]{ for(size_t i;(i=nx++)<NP.size();){ bool cp; int d; double n=subtree(NP[i].first,cap1,cp,d); lock_guard<mutex> l(mx); tot+=n; big.push_back({n,NP[i].first,NP[i].second}); } });
  for(auto&t:th) t.join(); th.clear(); sort(big.rbegin(),big.rend()); printf("lap %d: %zu repeating tops, %.4g nodes with cap %.2g; largest:",p,NP.size(),tot,cap1); for(int i=0;i<6&&i<(int)big.size();i++) printf(" %.3g(q=%d)",get<0>(big[i]),get<2>(big[i])); puts(""); fflush(stdout);
  vector<string> out(keep); auto t0=chrono::steady_clock::now();
  for(int i=0;i<keep;i++) th.emplace_back([&,i]{ bool cp; int d; double n=subtree(get<1>(big[i+skip]),cap2,cp,d); char b[200]; snprintf(b,200,"   top %d (repeats every %d): %s%.4g nodes, depth %d, %.0f s",i+1+skip,get<2>(big[i+skip]),cp?"at least ":"",n,d,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); out[i]=b; });
  for(auto&t:th) t.join(); for(auto&s:out) puts(s.c_str()); }
