// Largest zero run ever seen on an orbit of 13814, compared with the seed's own largest zero run.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static const int NX[3][2]={{1,2},{2,1},{2,0}}, OUT[3][2]={{0,0},{1,1},{0,1}};
static inline u128 F(u128 x){ u128 r=0; int s=0,i=0; while(x){int b=x&1; if(i>0) r|=((u128)OUT[s][b])<<(i-1); s=NX[s][b]; x>>=1; i++;} while(s!=2){ if(i>0) r|=((u128)OUT[s][0])<<(i-1); s=NX[s][0]; i++;} return r; }
static inline int zrun(u128 u){ int best=0,run=0; while(u){ if(u&1){ if(run>best)best=run; run=0;} else run++; u>>=1;} return best; }
int main(int argc,char**argv){
  int N=atoi(argv[1]); long long hist[40][12]; memset(hist,0,sizeof hist);
  unsigned long long worst[40]; int wd[40]; for(int i=0;i<40;i++){worst[i]=0;wd[i]=-9;}
  for(unsigned long long x0=2;x0<(1ULL<<N);x0++){
    int g0=zrun(x0); u128 x=x0; int mx=0;
    // run until the value repeats with period 6 (or 2)
    u128 hist6[8]; int h=0; int t=0;
    for(t=0;t<4000;t++){
      u128 y=F(x); int z=zrun(y); if(z>mx) mx=z;
      hist6[h%8]=x; h++;
      x=y;
      if(h>=7){ int rep=0; for(int k=0;k<8&&k<h;k++) if(hist6[k]==x) rep=1; if(rep) break; }
    }
    int d=mx-g0; if(d<-3)d=-3; if(d>8)d=8;
    if(g0<40){ hist[g0][d+3]++; if(mx-g0>wd[g0]){wd[g0]=mx-g0; worst[g0]=x0;} }
  }
  printf("seed's longest zero run g0 : seeds, largest later zero run minus g0 (max), example\n");
  for(int g=0;g<40;g++){ long long c=0; for(int d=0;d<12;d++) c+=hist[g][d]; if(c) printf("  g0=%2d: %9lld seeds, max excess %+d (seed %llu)\n",g,c,wd[g],worst[g]); }
  return 0;
}
