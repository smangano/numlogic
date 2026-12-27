// How fast do undisturbed rows of 1494 lose the chance to be as wide as they started? Random n-bit rows (top bit set):
// share with width >= n after t ticks. Usage: stay n T SAMPLES seed
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned __int128 U; typedef uint64_t L;
static const auto TB=[]{ array<array<uint16_t,256>,3> t; for(int q=0;q<3;q++) for(int b=0;b<256;b++){ int s=q,o=0; for(int i=0;i<8;i++){ int x=b>>i&1,e=s?!x:x; o|=e<<i; s=e?(s+1)%3:0; } t[q][b]=o|s<<8; } return t; }();
static inline U F(U x){ U o=0; int q=0; for(int i=0;x||q;i+=8){ uint16_t e=TB[q][(int)(x&255)]; o|=(U)(e&255)<<i; q=e>>8; x>>=8; } return o>>1; }
static int W(U x){ L h=x>>64,l=x; return h?128-__builtin_clzll(h):l?64-__builtin_clzll(l):0; }
int main(int c,char**a){ int n=atoi(a[1]),T=atoi(a[2]); long S=atol(a[3]); vector<long> up(T+1); double dr=0; mutex m; vector<thread> th;
  for(int j=0;j<4;j++) th.emplace_back([&,j]{ mt19937_64 g(atol(a[4])+j); vector<long> u(T+1); double d=0; for(long s=0;s<S/4;s++){ U x=((U)g()<<64)|g(); x=(x>>(128-n))|((U)1<<(n-1)); for(int t=1;t<=T;t++){ x=F(x); u[t]+=W(x)>=n; } d+=W(x)-n; } lock_guard<mutex> l(m); for(int t=0;t<=T;t++) up[t]+=u[t]; dr+=d; });
  for(auto&t:th) t.join(); printf("n %d, mean width change per tick %.4f\n",n,dr/S/T); for(int t=6;t<=T;t+=6) printf("t %d share %.3e  rate per tick since t/2 %.4f\n",t,(double)up[t]/S,t>=12?log((double)up[t/2]/max(1l,up[t]))/(t-t/2):0.0); }
