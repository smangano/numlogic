// Exact closure of the restricted system (see restricted.cpp) from every start below 2^N: H < 2^(N-k), all blocks. Starts nest, so one visited set serves all N.
// Reports the widest row (k + width of H) per N, or that the closure passed the bar / hit the state cap. Usage: exact k NMAX BAR CAP file
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U; typedef uint64_t L;
static inline U G(int q,U y){ U o=0; int i=0; while(y||q){ int b=(int)(y&1); y>>=1; int e=q?!b:b; o|=(U)e<<i++; q=e?(q+1)%3:0; } return o>>1; }
static int W(U x){ L h=x>>64,l=x; return h?128-__builtin_clzll(h):l?64-__builtin_clzll(l):0; }
struct St{ U h; L s; bool operator==(const St&o)const{ return h==o.h&&s==o.s; } };
struct Hs{ size_t operator()(const St&x)const{ L z=((L)x.h^(L)(x.h>>64)*0xff51afd7ed558ccdull^x.s*0xc2b2ae3d27d4eb4full)*0x9e3779b97f4a7c15ull; return z^(z>>29);} };
int main(int c,char**a){ int k=atoi(a[1]),NM=atoi(a[2]),B=atoi(a[3]); size_t CAP=atoll(a[4]); ifstream f(a[5]); int m; f>>m; vector<array<L,4>> tab(m); for(auto&r:tab) for(auto&x:r) f>>x; L full=(1ull<<m)-1;
  unordered_set<St,Hs> S; vector<St> st; int mw=0; printf("%s (%d states), widest row by N:",a[5],m);
  for(int N=k;N<=NM;N++){ L lo=N==k?0:1ull<<(N-k-1),hi=1ull<<(N-k); for(L h=lo;h<hi;h++) if(S.insert({h,full}).second) st.push_back({h,full}); bool stop=false;
    while(!st.empty()&&!stop){ St z=st.back(); st.pop_back(); mw=max(mw,W(z.h)); int h=(int)(z.h&1); for(int q=0;q<2;q++){ L s2=0; for(L s=z.s;s;s&=s-1) s2|=tab[__builtin_ctzll(s)][2*q+h]; if(!s2) continue; U y=G(q,z.h); if(W(y)>B||S.size()>=CAP){ stop=true; mw=max(mw,W(y)); break; } if(S.insert({y,s2}).second) st.push_back({y,s2}); } }
    if(stop){ printf(" %d:%s(%d)",N,S.size()>=CAP?"cap":"PASSES",k+mw); break; } printf(" %d:%d",N,k+mw); fflush(stdout); } printf(" | states %zu\n",S.size()); }
