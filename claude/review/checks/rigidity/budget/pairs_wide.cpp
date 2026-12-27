// Is the exchange a <-> b at cut k ever able to pass B bits when wide starts are allowed? Best-first search from random n-bit seeds.
// Usage: pairs_wide n k B CAP SEEDS rng threads < pairs("a b" per line)   Output: a b status(1 = passed B bits) seed widest seeds_tried
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned __int128 U; typedef uint64_t L;
static inline U F(U x){ U out=0; int q=0,i=0; while(x||q){ int b=(int)(x&1); x>>=1; int e=(q==0)?b:!b; out|=(U)e<<i++; q=e?(q+1)%3:0; } return out>>1; }
static int W(U x){ L h=x>>64,l=x; return h?128-__builtin_clzll(h):l?64-__builtin_clzll(l):0; }
struct Hs{ size_t operator()(U x)const{ L z=((L)x^(L)(x>>64)*0xff51afd7ed558ccdull)*0x9e3779b97f4a7c15ull; return z^(z>>29);} };
int main(int c,char**a){ int n=atoi(a[1]),k=atoi(a[2]),B=atoi(a[3]); size_t CAP=atoll(a[4]); int SD=atoi(a[5]); L rs=atoll(a[6]); int T=atoi(a[7]); vector<pair<L,L>> P; L x,y; while(cin>>x>>y) P.push_back({x,y}); mutex mp; atomic<size_t> nx(0); L V=1ull<<k;
  auto job=[&]{ for(size_t i;(i=nx++)<P.size();){ auto[p,r]=P[i]; L d=p^r; mt19937_64 g(rs+i*1000003); int best=0; bool ok=false; L sd=0; int tr=0; for(;tr<SD&&!ok;tr++){ L s=(g()>>(64-n))|(1ull<<(n-1)); s=(s&~(V-1))|(g()&1?p:r); unordered_set<U,Hs> S; vector<vector<U>> q(B+1); int top=0; auto visit=[&](U z){ int w=W(z); if(w>best){best=w; sd=s;} if(w>B){ ok=true; return; } if(S.insert(z).second){ q[w].push_back(z); top=max(top,w);} }; visit(s);
        while(!ok&&S.size()<CAP){ while(top>0&&q[top].empty()) top--; if(q[top].empty()) break; U z=q[top].back(); q[top].pop_back(); visit(F(z)); L l=(L)z&(V-1); if(!ok&&(l==p||l==r)) visit(z^(U)d); } }
      string o=to_string(p)+" "+to_string(r)+" "+(ok?"1 ":"0 ")+to_string(sd)+" "+to_string(best)+" "+to_string(tr); lock_guard<mutex> l(mp); puts(o.c_str()); fflush(stdout); } };
  vector<thread> th; for(int i=0;i<T;i++) th.emplace_back(job); for(auto&t:th) t.join(); }
