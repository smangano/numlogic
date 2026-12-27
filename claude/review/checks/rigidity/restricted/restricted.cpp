// Codex's quotient system R restricted to the paths a block reader can follow. State = (H, set of blocks the reader may be in).
// H -> g_c(H) with letter 2c + (H mod 2); the set moves by the reader's automaton (nfa.py); a path dies when the set is empty.
// Start: H = 0, all blocks (any start below 2^k). Beam: keep the BEAM widest H per tick, ties at random. A pass is a genuine escape.
// Usage: restricted B BEAM TICKS rng files...
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned __int128 U; typedef uint64_t L;
static inline U G(int q,U y){ U o=0; int i=0; while(y||q){ int b=(int)(y&1); y>>=1; int e=q?!b:b; o|=(U)e<<i++; q=e?(q+1)%3:0; } return o>>1; }
static int W(U x){ L h=x>>64,l=x; return h?128-__builtin_clzll(h):l?64-__builtin_clzll(l):0; }
struct St{ U h; L s; bool operator==(const St&o)const{ return h==o.h&&s==o.s; } };
struct Hs{ size_t operator()(const St&x)const{ L z=((L)x.h^(L)(x.h>>64)*0xff51afd7ed558ccdull^x.s*0xc2b2ae3d27d4eb4full)*0x9e3779b97f4a7c15ull; return z^(z>>29);} };
int main(int c,char**a){ int B=atoi(a[1]); size_t BM=atoll(a[2]); int T=atoi(a[3]); L rs=atoll(a[4]); mutex mp; atomic<int> nx(5);
  auto job=[&]{ for(int i;(i=nx++)<c;){ ifstream f(a[i]); int m; f>>m; vector<array<L,4>> tab(m); for(auto&r:tab) for(auto&x:r) f>>x; mt19937_64 g(rs);
      vector<St> cur{{0,m==64?~0ull:(1ull<<m)-1}}; int best=0,t=0; bool ok=false; double both=0,n=0;
      for(;t<T&&!ok&&!cur.empty();t++){ unordered_set<St,Hs> S; for(auto&z:cur){ int h=(int)(z.h&1),cnt=0; for(int q=0;q<2;q++){ L s2=0; for(L s=z.s;s;s&=s-1) s2|=tab[__builtin_ctzll(s)][2*q+h]; if(!s2) continue; cnt++; U y=G(q,z.h); int w=W(y); best=max(best,w); if(w>B) ok=true; else S.insert({y,s2}); } both+=cnt==2; n++; }
        vector<tuple<int,L,const St*>> key; for(auto&z:S) key.push_back({-W(z.h),g(),&z}); size_t k=min(BM,key.size()); partial_sort(key.begin(),key.begin()+k,key.end()); vector<St> nw; for(size_t j=0;j<k;j++) nw.push_back(*get<2>(key[j])); cur.swap(nw); }
      lock_guard<mutex> l(mp); printf("%s: %d states: %s, widest high part %d bits, ticks %d, share of kept rows with both controls allowed %.3f\n",a[i],m,ok?"ESCAPES":cur.empty()?"all paths died":"no escape found",best,t,both/max(n,1.0)); fflush(stdout); } };
  vector<thread> th; for(int i=0;i<4;i++) th.emplace_back(job); for(auto&t:th) t.join(); }
