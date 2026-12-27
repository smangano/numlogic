// For every pair of column classes at cut k: merge just that pair and compute the exact closure from every start below 2^N, N = k..NMAX
// (pairs (H, set of classes), see restricted/). Output per pair: words, sizes, first N where the widest row exceeds 2N+1 (0 = never), widest at NMAX.
// Usage: pairmerge k NMAX CAP cls_k.txt
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned __int128 U; typedef uint64_t L;
static inline U G(int q,U y){ U o=0; int i=0; while(y||q){ int b=(int)(y&1); y>>=1; int e=q?!b:b; o|=(U)e<<i++; q=e?(q+1)%3:0; } return o>>1; }
static int W(U x){ L h=x>>64,l=x; return h?128-__builtin_clzll(h):l?64-__builtin_clzll(l):0; }
struct St{ U h; L s; bool operator==(const St&o)const{ return h==o.h&&s==o.s; } };
struct Hs{ size_t operator()(const St&x)const{ L z=((L)x.h^(L)(x.h>>64)*0xff51afd7ed558ccdull^x.s*0xc2b2ae3d27d4eb4full)*0x9e3779b97f4a7c15ull; return z^(z>>29);} };
int main(int c,char**a){ int k=atoi(a[1]),NM=atoi(a[2]); size_t CAP=atoll(a[3]); ifstream f(a[4]); int n; f>>n; vector<array<int,4>> nx(n); for(auto&r:nx) for(auto&x:r) f>>x; vector<string> nm(n); vector<int> sz(n); for(int i=0;i<n;i++) f>>nm[i]>>sz[i];
  vector<pair<int,int>> P; P.push_back({-1,-1}); int MAXW=c>6?atoi(a[6]):1<<30; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(sz[i]+sz[j]<=MAXW) P.push_back({i,j}); atomic<size_t> at(c>5?atoll(a[5]):0); mutex mp;
  auto job=[&]{ for(size_t p;(p=at++)<P.size();){ auto[x,y]=P[p]; vector<array<L,4>> tab(n); for(int i=0;i<n;i++) for(int l=0;l<4;l++){ L m=0; auto add=[&](int s){ if(nx[s][l]>=0) m|=1ull<<nx[s][l]; }; add(i); if(i==x) add(y); if(i==y) add(x); tab[i][l]=m; }
      // sets of classes are closed under the merge: reaching x means y is available too
      auto close=[&](L s){ if(x>=0&&(s>>x&1||s>>y&1)) s|=(1ull<<x)|(1ull<<y); return s; };
      unordered_set<St,Hs> S; vector<St> st; int mw=0,firstbad=0; bool cap=false; L full=n==64?~0ull:(1ull<<n)-1;
      for(int N=k;N<=NM&&!firstbad&&!cap;N++){ L lo=N==k?0:1ull<<(N-k-1),hi=1ull<<(N-k); for(L h=lo;h<hi;h++) if(S.insert({h,full}).second) st.push_back({h,full});
        while(!st.empty()){ St z=st.back(); st.pop_back(); int h=(int)(z.h&1); for(int q=0;q<2;q++){ L s2=0; for(L s=z.s;s;s&=s-1) s2|=tab[__builtin_ctzll(s)][2*q+h]; if(!s2) continue; s2=close(s2); U v=G(q,z.h); mw=max(mw,W(v)); if(W(v)>100||S.size()>=CAP){ cap=true; break; } if(S.insert({v,s2}).second) st.push_back({v,s2}); } if(cap) break; }
        if(k+mw>2*N+1) firstbad=N; }
      lock_guard<mutex> l(mp); if(x<0) printf("none - 0 0 %d %d %d\n",firstbad,k+mw,(int)cap); else printf("%s %s %d %d %d %d %d\n",nm[x].c_str(),nm[y].c_str(),sz[x],sz[y],firstbad,k+mw,(int)cap); fflush(stdout); } };
  vector<thread> th; for(int i=0;i<4;i++) th.emplace_back(job); for(auto&t:th) t.join(); }
