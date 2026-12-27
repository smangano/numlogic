// 1494 with the lowest bit free: x = 2y + b, y' = scan_q(y) >> 1, q = A (b = 0) or B (b = 1). Exact form of driver.cpp:
// every word of p choices counts as its own start (so every rotation is a separate run from y = 0), and each run goes on
// until the pair (y, position in the word) repeats exactly. Usage: driver_exact P T   (T = tick limit, rows up to 512 bits)
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std; typedef array<uint64_t,8> R;
static bool step(R&y,int q){ R z{}; int top=-1; for(int i=7;i>=0;i--) if(y[i]){ top=i*64+63-__builtin_clzll(y[i]); break; } if(top>500) return false;
  for(int i=0;i<=top||q;i++){ int b=(y[i>>6]>>(i&63))&1; int e=q?!b:b; if(e) z[i>>6]|=1ull<<(i&63); q=e?(q+1)%3:0; }
  for(int i=0;i<8;i++) y[i]=(z[i]>>1)|(i<7?z[i+1]<<63:0); return true; }
static int W(const R&y){ for(int i=7;i>=0;i--) if(y[i]) return i*64+64-__builtin_clzll(y[i]); return 0; }
int main(int c,char**a){ int P=atoi(a[1]); long T=atol(a[2]);
  for(int p=1;p<=P;p++){ atomic<uint32_t> nx{0}; mutex m; long rep=0,un=0,longest=0; int wid=0; vector<thread> th;
    for(int t=0;t<4;t++) th.emplace_back([&]{ long r=0,u=0,lg=0; int wd=0; for(uint32_t w;(w=nx++)<(1u<<p);){ R y{},s{}; long pw=1,l=0; bool ok=false; // Brent on whole laps of p ticks
          for(long n=0;n*p<T;n++){ bool in=true; for(int i=0;i<p&&in;i++){ in=step(y,(w>>i)&1); wd=max(wd,W(y)); } if(!in) break; l++; if(y==s){ ok=true; lg=max(lg,(n+1)*p); break; } if(l==pw){ s=y; pw*=2; l=0; } }
          if(ok) r++; else { u++; lock_guard<mutex> g(m); printf("  no repeat: p %d word %u width %d\n",p,w,W(y)); } }
        lock_guard<mutex> g(m); rep+=r; un+=u; longest=max(longest,lg); wid=max(wid,wd); });
    for(auto&x:th) x.join(); printf("p %2d: %ld words, repeat found for %ld, none within the limit for %ld, latest repeat at tick %ld, widest y %d bits\n",p,1l<<p,rep,un,longest,wid); fflush(stdout); } }
