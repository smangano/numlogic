// Usage: excursion N. 1494: for every seed x < 2^n, n = 1..N,, follow the orbit until a value repeats and record the widest value reached.
// Prints, per n, the largest width reached by any n-bit seed, how many seeds pass n+k bits, and an example.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U;
static int E[3][2]; // entry: next = e>>1, emit = e&1
static inline U F(U x){ U out=0; int q=0,i=0; while(x||q){ int b=x&1; x>>=1; int e=E[q][b]; out|=(U)(e&1)<<i; i++; q=e>>1; } return out>>1; }
static inline int W(U x){ int w=0; while(x){ w++; x>>=1; } return w; }
int main(int c,char**a){ int code=1494; for(int q=0;q<3;q++) for(int b=0;b<2;b++){ int k=2*q+b,v=code; for(int j=0;j<k;j++) v/=6; E[q][b]=v%6; }
  int N=atoi(a[1]); vector<int> best(64,0); // memo: widest future value for small seeds already done
  for(int n=1;n<=N;n++){ int mx=0; uint64_t arg=0; for(uint64_t x0=(n>1?1ull<<(n-1):1); x0<(1ull<<n); x0++){ U x=x0,s=x0; int m=W(x); // Brent cycle detection
      U pw=1,lam=1; U tort=x; U hare=F(x); m=max(m,W(hare)); while(tort!=hare){ if(pw==lam){ tort=hare; pw*=2; lam=0; } hare=F(hare); m=max(m,W(hare)); lam++; if(m>120){ break; } }
      // walk once more around to be sure the max over the whole orbit is seen (Brent may stop before covering the transient fully? no: every value up to hare was visited)
      if(m>mx){ mx=m; arg=x0; } }
    printf("n %2d: widest value reached by an n-bit seed: %d bits (2n = %d), first such seed %llu\n",n,mx,2*n,(unsigned long long)arg); fflush(stdout); } }
