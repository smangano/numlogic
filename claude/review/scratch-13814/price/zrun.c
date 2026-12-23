// Longest interior zero run along orbits of 13814: does it ever grow?
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int nxt[3][2], out[3][2];
static inline u128 tick(u128 x){ int q=0; u128 v=0; int i=0; while((x>>i)!=0){ int b=(int)((x>>i)&1); if(i&&out[q][b]) v|=((u128)1)<<(i-1); q=nxt[q][b]; i++; }
  for(int j=0;j<3;j++){ if(i&&out[q][0]) v|=((u128)1)<<(i-1); q=nxt[q][0]; i++; } return v; }
static inline int zmax(u128 x, int skiplow){ int best=0, cur=0, seen=0; while(x){ if(x&1){ if(seen||!skiplow){ if(cur>best) best=cur; } seen=1; cur=0; } else cur++; x>>=1; } return best; }
int main(int argc,char**argv){ long code=13814; int N=atoi(argv[1]);
  for(int q=0;q<3;q++)for(int b=0;b<2;b++){ int v=code%6; code/=6; nxt[q][b]=v/2; out[q][b]=v&1; }
  long up1=0, up2=0, tot=0; int worst1=0, worst2=0; uint64_t w1x=0,w2x=0; long big2=0; int maxnew=0; uint64_t mnx=0;
  for(uint64_t x=1;x<((uint64_t)1<<N);x++){ u128 y=x; int z0=zmax(y,0), zp=z0, zpp=-1; int t=0; u128 h[6]; for(int i=0;i<6;i++) h[i]=(u128)-1; int hp=0;
    for(;;){ h[hp]=y; hp=(hp+1)%6; y=tick(y); t++; if(y<2||y==h[hp]) break; int z=zmax(y,0); tot++;
      if(z>zp){ up1++; if(z-zp>worst1){worst1=z-zp; w1x=x;} }
      if(zpp>=0 && z>zpp && z>2){ up2++; if(z-zpp>worst2){worst2=z-zpp;w2x=x;} }
      if(t>=2 && z>z0 && z>maxnew){ maxnew=z; mnx=x; }
      zpp=zp; zp=z; } }
  printf("N=%d steps %ld: one-tick increases %ld (largest +%d at seed %llu); two-tick increases above length 2: %ld (largest +%d at seed %llu); longest zero run exceeding the seed's own, at tick>=2: %d (seed %llu)\n",N,tot,up1,worst1,(unsigned long long)w1x,up2,worst2,(unsigned long long)w2x,maxnew,(unsigned long long)mnx);
  return 0; }
