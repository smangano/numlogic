// 1494, ordinary shifted tick F. For every seed x of exactly n bits (n <= N): gain g(x) = (widest value on the orbit) - n, and the tick of the first peak.
// Prints C(h) = least n with some n-bit seed of gain >= h, the number of such seeds of that width, the least one, its peak tick,
// and the ticks at which that seed sets width records (to see how many "segments" a minimal climb has).
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U;
static int E[3][2];
static inline U F(U x){ U out=0; int q=0,i=0; while(x||q){ int b=x&1; x>>=1; int e=E[q][b]; out|=(U)(e&1)<<i; i++; q=e>>1; } return out>>1; }
static inline int W(U x){ int w=0; while(x){ w++; x>>=1; } return w; }
static int gain(uint64_t x0,int n,int*peakt){ U tort=x0,hare=F(x0); int m=max(n,W(hare)),pt=(W(hare)>n)?1:0; U pw=1,lam=1; int t=1;
  while(tort!=hare){ if(pw==lam){ tort=hare; pw*=2; lam=0; } hare=F(hare); t++; int w=W(hare); if(w>m){ m=w; pt=t; } lam++; } *peakt=pt; return m-n; }
int main(int c,char**a){ int code=1494; for(int q=0;q<3;q++) for(int b=0;b<2;b++){ int k=2*q+b,v=code; for(int j=0;j<k;j++) v/=6; E[q][b]=v%6; }
  int N=atoi(a[1]); int have=0;
  for(int n=1;n<=N;n++){ int mx=0; vector<uint64_t> cnt(64,0), first(64,0); vector<int> pk(64,0);
    for(uint64_t x=(n>1?1ull<<(n-1):1); x<(1ull<<n); x++){ int pt; int g=gain(x,n,&pt); mx=max(mx,g); for(int h=1;h<=g;h++){ if(!cnt[h]){ first[h]=x; pk[h]=pt; } cnt[h]++; } }
    for(int h=have+1;h<=mx;h++){ uint64_t x=first[h]; printf("C(%d) = %d: %llu seeds of that width, least %llu = ",h,n,(unsigned long long)cnt[h],(unsigned long long)x);
      for(int i=n-1;i>=0;i--) putchar('0'+((x>>i)&1)); printf(", peak tick %d, record ticks:",pk[h]); U y=x; int m=n; for(int t=1;t<=pk[h];t++){ y=F(y); if(W(y)>m){ m=W(y); printf(" %d(+%d)",t,m-n); } } puts(""); }
    have=max(have,mx); fflush(stdout); } }
