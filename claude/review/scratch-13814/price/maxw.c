// For each width n, the largest width reached on any orbit from an n-bit seed, and the seeds attaining it.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int nxt[3][2], out[3][2];
static inline u128 tick(u128 x){ int q=0; u128 v=0; int i=0; while((x>>i)!=0){ int b=(int)((x>>i)&1); if(i&&out[q][b]) v|=((u128)1)<<(i-1); q=nxt[q][b]; i++; }
  for(int j=0;j<3;j++){ if(i&&out[q][0]) v|=((u128)1)<<(i-1); q=nxt[q][0]; i++; } return v; }
static inline int width(u128 x){ int n=0; while(x){n++; x>>=1;} return n; }
int main(int argc,char**argv){ long code=atol(argv[1]); int lo=atoi(argv[2]), hi=atoi(argv[3]);
  for(int q=0;q<3;q++)for(int b=0;b<2;b++){ int v=code%6; code/=6; nxt[q][b]=v/2; out[q][b]=v&1; }
  for(int n=lo;n<=hi;n++){ int best=0; uint64_t arg[6]; int na=0; long cnt=0; int bestfinal=0; int maxT=0;
    for(uint64_t x=(uint64_t)1<<(n-1); x<((uint64_t)1<<n); x++){ u128 y=x; int mw=n; int t=0; u128 h[6]; int hp=0; for(int i=0;i<6;i++) h[i]=(u128)-1;
      for(;;){ h[hp]=y; hp=(hp+1)%6; y=tick(y); t++; int w=width(y); if(w>mw) mw=w; if(y==h[hp]||y<2) break; if(t>100000){ printf("LONG %llu\n",(unsigned long long)x); break; } }
      if(t>maxT) maxT=t;
      if(mw>best){best=mw; na=0; cnt=0;} if(mw==best){ cnt++; if(na<6) arg[na++]=x; } }
    printf("n=%d max width %d (2n%+d) seeds %ld longest transient %d:",n,best,best-2*n,cnt,maxT); for(int i=0;i<na;i++) printf(" %llu",(unsigned long long)arg[i]); printf("\n"); fflush(stdout); }
  return 0; }
