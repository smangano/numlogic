// For every n-bit seed: growth of the width after tick n, after tick 2n; latest tick at which a new maximum width is set.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int nxt[3][2], out[3][2];
static inline u128 tick(u128 x){ int q=0; u128 v=0; int i=0; while((x>>i)!=0){ int b=(int)((x>>i)&1); if(i&&out[q][b]) v|=((u128)1)<<(i-1); q=nxt[q][b]; i++; }
  for(int j=0;j<3;j++){ if(i&&out[q][0]) v|=((u128)1)<<(i-1); q=nxt[q][0]; i++; } return v; }
static inline int width(u128 x){ int n=0; while(x){n++; x>>=1;} return n; }
int main(int argc,char**argv){ long code=13814; int lo=atoi(argv[1]), hi=atoi(argv[2]);
  for(int q=0;q<3;q++)for(int b=0;b<2;b++){ int v=code%6; code/=6; nxt[q][b]=v/2; out[q][b]=v&1; }
  for(int n=lo;n<=hi;n++){ int g1=0,g2=0,lat=0; uint64_t a1=0,a2=0,al=0; int gtop=0; uint64_t at=0;
    for(uint64_t x=(uint64_t)1<<(n-1); x<((uint64_t)1<<n); x++){ u128 y=x; int t=0; u128 h[6]; int hp=0; for(int i=0;i<6;i++) h[i]=(u128)-1; int wn=-1,w2n=-1,mx=n,mxt=0,m1=0,m2=0;
      for(;;){ if(t==n) wn=width(y); if(t==2*n) w2n=width(y); h[hp]=y; hp=(hp+1)%6; y=tick(y); t++; int w=width(y); if(w>mx){mx=w;mxt=t;} if(wn>=0&&w-wn>m1) m1=w-wn; if(w2n>=0&&w-w2n>m2) m2=w-w2n; if(y==h[hp]||y<2) break; }
      if(m1>g1){g1=m1;a1=x;} if(m2>g2){g2=m2;a2=x;} if(mxt>lat){lat=mxt;al=x;} }
    printf("n=%d: largest growth after tick n: %d (seed %llu); after tick 2n: %d (seed %llu); latest new maximum at tick %d = %.2fn (seed %llu)\n",n,g1,(unsigned long long)a1,g2,(unsigned long long)a2,lat,(double)lat/n,(unsigned long long)al); fflush(stdout); }
  return 0; }
