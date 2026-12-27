// Can a reader that merges whole blocks of column classes at cut k be escaped? From each row: F(row), and F of the row with its low k bits
// replaced by one random member of every other class in its block. Tick by tick, keep the BEAM widest rows, ties at random, from 64 random n-bit seeds.
// Every kept row comes from a real path. Usage: beamblock n k B BEAM TICKS rng files...
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned __int128 U; typedef uint64_t L;
static inline U F(U x){ U o=0; int q=0,i=0; while(x||q){ int b=(int)(x&1); x>>=1; int e=q==0?b:!b; o|=(U)e<<i++; q=e?(q+1)%3:0; } return o>>1; }
static int W(U x){ L h=x>>64,l=x; return h?128-__builtin_clzll(h):l?64-__builtin_clzll(l):0; }
struct Hs{ size_t operator()(U x)const{ L z=((L)x^(L)(x>>64)*0xff51afd7ed558ccdull)*0x9e3779b97f4a7c15ull; return z^(z>>29);} };
int main(int c,char**a){ int n=atoi(a[1]),k=atoi(a[2]),B=atoi(a[3]); size_t BM=atoll(a[4]); int T=atoi(a[5]); L rs=atoll(a[6]); L V=1ull<<k; mutex mp; atomic<int> nx(7);
  auto job=[&]{ for(int i;(i=nx++)<c;){ ifstream f(a[i]); double rate; int m; f>>rate>>m; vector<int> bl(V),cl(V); map<int,map<int,vector<L>>> M; L x; int b,d; while(f>>x>>b>>d){ bl[x]=b; cl[x]=d; M[b][d].push_back(x);} 
      mt19937_64 g(rs); vector<U> cur; for(int j=0;j<64;j++) cur.push_back((g()>>(64-n))|(1ull<<(n-1))); int best=0,t=0; bool ok=false;
      for(;t<T&&!ok;t++){ unordered_set<U,Hs> S; for(U z:cur){ L l=(L)z&(V-1); auto put=[&](U y){ U w=F(y); int ww=W(w); best=max(best,ww); if(ww>B) ok=true; else S.insert(w); }; put(z); for(auto&[e,v]:M[bl[l]]) if(e!=cl[l]) put(z^(U)(l^v[g()%v.size()])); if(ok) break; }
        vector<pair<int,L>> o; vector<U> r(S.begin(),S.end()); vector<tuple<int,L,int>> key; for(int j=0;j<(int)r.size();j++) key.push_back({-W(r[j]),g(),j}); size_t h=min(BM,key.size()); partial_sort(key.begin(),key.begin()+h,key.end()); cur.clear(); for(size_t j=0;j<h;j++) cur.push_back(r[get<2>(key[j])]); }
      lock_guard<mutex> l(mp); printf("cut %d, %3d states, adds %.4f per tick: %s, widest %d, ticks %d\n",k,m,rate,ok?"PASSES":"no pass",best,t); fflush(stdout); } };
  vector<thread> th; for(int i=0;i<2;i++) th.emplace_back(job); for(auto&t:th) t.join(); }
