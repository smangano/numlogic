// Predict the work of count.cpp at lap p without running it.
// Tops whose row repeats inside the lap are counted in full (each up to a node cap).
// The other tops are sampled uniformly (random cyclic words with no two adjacent ones) for a time budget.
// Usage: cost p seconds cap [seed]
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef uint64_t L; int p; L m;
static inline L rot(L x,int g){return g?(((x>>g)|(x<<(p-g)))&m):x;}
static int period(L x){ for(int g=1;g<=p;g++) if(p%g==0&&rot(x,g)==x) return g; return p; }
struct R{uint64_t a,b;R(uint64_t s){a=s*0x9E3779B97F4A7C15ull+1;b=s^0xD1B54A32D192ED03ull;for(int i=0;i<9;i++)n();}uint64_t n(){uint64_t x=a,y=b;a=y;x^=x<<23;b=x^y^(x>>17)^(y>>26);return b+y;}double d(){return (n()>>11)*0x1.0p-53;}};
static double subtree(L u0,double cap,bool&capped){ struct N{L u,v;}; static thread_local vector<N> st; st.clear(); st.push_back({u0,0}); double n=0; capped=false;
  while(!st.empty()){ N q=st.back(); st.pop_back(); if(++n>cap){capped=true;return n;} L u=q.u,s=rot(u,1)^q.v,one=rot(s,p-1),need=one|(s&~u),zero=rot(~s&m&u,p-1); if(need&zero) continue; L nn=~s&~u&m; if(nn&need&rot(need,1)) continue; L fr=m&~need&~zero; fr&=~(nn&rot(need,1)); fr&=~rot(nn&need,p-1);
    size_t b=st.size(); st.push_back({need,u}); for(L x=fr;x;x&=x-1){ int t=__builtin_ctzll(x),pr=(t+p-1)%p,ne=(t+1)%p; size_t e=st.size(); for(size_t k=b;k<e;k++){ L w=st[k].u; if(((nn>>pr&1)&&(w>>pr&1))||((nn>>t&1)&&(w>>ne&1))) continue; st.push_back({w|(1ull<<t),u}); } } }
  return n; }
static vector<L> necklaces(int n){ vector<L> out; vector<int> w(n+1,0); function<void(int,int)> gen=[&](int t,int q){ if(t>n){ if(q==n){ if(w[1]&&w[n]) return; L x=0; for(int i=1;i<=n;i++) if(w[i]) x|=1ull<<(i-1); if(x) out.push_back(x);} return; } int z=w[t-q]; for(int j=z;j<2;j++){ if(j&&t>1&&w[t-1]) continue; w[t]=j; gen(t+1,j==z?q:t);} w[t]=0; }; gen(1,1); return out; }
int main(int c,char**a){ p=atoi(a[1]); m=(1ull<<p)-1; double bud=atof(a[2]),cap=atof(a[3]); int seed=c>4?atoi(a[4]):1; double bud1=c>5?atof(a[5]):1e9, cap1=c>6?atof(a[6]):cap; size_t npDone=0; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  vector<pair<L,int>> NP; for(int q=2;q<p;q++) if(p%q==0) for(L x:necklaces(q)){ L X=0; for(int k=0;k<p;k+=q) X|=x<<k; NP.push_back({X,q}); }
  vector<double> g(p+3); g[0]=1; g[1]=1; for(int j=2;j<p+3;j++) g[j]=g[j-1]+g[j-2];           // g[k+1] = linear words of length k
  double lucas=g[p]+g[p-2]-0; // cyclic words of length p with no two adjacent ones = F(p+1)+F(p-1)
  double npw=1; for(auto&z:NP) npw+=z.second; double prim=lucas-npw;        // minus the zero word and the repeating words
  mutex mx; double npN=0,npT=0,npMax=0; int npCap=0; atomic<size_t> nx(0); vector<thread> th;
  for(int id=0;id<4;id++) th.emplace_back([&]{ { mt19937_64 gg(3); } for(size_t i;el()<bud1&&(i=nx++)<NP.size();){ bool cp; double n=subtree(NP[i].first,cap1,cp); lock_guard<mutex> l(mx); npN+=n; npT+=n*NP[i].second; npMax=max(npMax,n); npCap+=cp; npDone++; } });
  for(auto&t:th) t.join(); th.clear(); double t1=el();
  double S=0,S2=0,Mx=0,k=0; int capN=0; double nodes2=0;
  for(int id=0;id<4;id++) th.emplace_back([&,id]{ R r(seed*1000+id); double s=0,s2=0,mxl=0,kk=0,cc=0;
    while(el()<t1+bud){ L x; for(;;){ x=0; int prev=0; for(int i=0;i<p;i++){ int kr=p-i; int b=0; if(!prev) b=r.d()*g[kr+1]<g[kr-1]; if(b) x|=1ull<<i; prev=b; } if((x&1)&&(x>>(p-1)&1)) continue; if(x&&period(x)==p) break; }
      bool cp; double n=subtree(x,cap,cp); s+=n; s2+=n*n; mxl=max(mxl,n); kk++; cc+=cp; }
    lock_guard<mutex> l(mx); S+=s; S2+=s2; Mx=max(Mx,mxl); k+=kk; capN+=cc; });
  for(auto&t:th) t.join(); double t2=el(); double mean=S/k,sd=sqrt(max(0.0,S2/k-mean*mean));
  double estN=npN+prim/p*mean, se=prim/p*sd/sqrt(k), estT=1+npT+prim*mean; double rate=(npN+S)/t2;
  printf("lap %d | repeating tops %zu of %zu: %.4g nodes (largest %.3g, capped %d) in %.0f s | other tops %.4g, sampled %.0f: mean %.4g, largest %.3g, capped %d\n",p,npDone,NP.size(),npN,npMax,npCap,t1,prim/p,k,mean,Mx,capN);
  printf("   predicted nodes %.4g +- %.2g, T/2^p %.4g, rate %.3g nodes/s on 4 threads => %.3g hours here\n",estN,se,estT/pow(2,p),rate,estN/rate/3600); }
