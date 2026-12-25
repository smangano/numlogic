// glider_runs.c - longest stretch of the move sequence of real orbits of 1494 that follows the glider's
// periodic pattern G G G S (any phase).  Sanity check for the adversarial bound of 47.  Usage: ./glider_runs nbits ticks
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static inline u128 tick(u128 x){ u128 y=0; int q=0; for(int i=0;(x>>i)||q;i++){ int b=(int)((x>>i)&1),o; if(q==0){o=b;q=b?1:0;} else if(q==1){o=b^1;q=o?2:0;} else {o=b^1;q=0;} y|=(u128)o<<i; } return y>>1; }
static inline int width(u128 x){ int w=0; while(x){w++;x>>=1;} return w; }
int main(int c,char**v){ int n=atoi(v[1]); int T=atoi(v[2]); int best=0; unsigned long long arg=0; long hist[64]={0};
  for(unsigned long long s=1;s<(1ULL<<n);s++){ u128 x=s; int w=width(x); char mv[2048]; int m=0;
    for(int t=0;t<T&&x;t++){ u128 y=tick(x); int w2=width(y); mv[m++]=(w2==w+1); x=y; w=w2; }
    // longest window matching pattern p[(i+ph)%4] with p = G G S G
    int loc=0; for(int ph=0;ph<4;ph++){ int run=0; for(int i=0;i<m;i++){ int want=((i+ph)%4)!=2; if(mv[i]==want){ run++; if(run>loc) loc=run; } else run=0; } }
    if(loc<64) hist[loc]++; if(loc>best){best=loc;arg=s;} }
  printf("inputs below 2^%d, %d ticks each: longest glider stretch %d at input %llu\n",n,T,best,arg);
  printf("histogram of the longest stretch:"); for(int k=0;k<64;k++) if(hist[k]) printf(" %d:%ld",k,hist[k]); printf("\n"); return 0; }
