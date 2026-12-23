// Next-lock map on (phase, remainder) for scanner 13814.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static const int NX[3][2]={{1,2},{2,1},{2,0}}, OUT[3][2]={{0,0},{1,1},{0,1}};
static const int Q[6]={0,1,0,1,1,1};
static const int V[6]={23,9,21,26,29,11}, W[6]={15,21,27,29,11,23}, EN[6]={3,5,11,13,3,3};
static inline u128 G(u128 u,int q){ // scan from state q, drop the first output bit
  u128 r=0; int s=q; int i=0;
  while(u){ int b=u&1; if(i>0) r|=((u128)OUT[s][b])<<(i-1); s=NX[s][b]; u>>=1; i++; }
  // trailing zeros until state C with nothing to write
  while(s!=2){ if(i>0) r|=((u128)OUT[s][0])<<(i-1); s=NX[s][0]; i++; }
  return r;
}
static inline int wid(u128 u){int w=0; while(u){w++;u>>=1;} return w;}
int main(int argc,char**argv){
  int N=atoi(argv[1]); int mode=argc>2?atoi(argv[2]):0;
  // for every phase and remainder below 2^N: run to the next lock or ending
  long long hist[64][40]; memset(hist,0,sizeof hist);
  int maxd[64]; unsigned long long arg[64]; int argp[64]; for(int i=0;i<64;i++){maxd[i]=-99;arg[i]=0;argp[i]=0;}
  for(int ph=0;ph<6;ph++) for(unsigned long long u0=2;u0<(1ULL<<N);u0++){
    // feature: number of zeros below the top bit that sit in runs of length >=2 ; longest zero run
    int n=wid(u0); int z2=0, run=0, zmax=0;
    for(int i=0;i<n;i++){ if(!((u0>>i)&1)) run++; else { if(run>=2) z2+=run; if(run>zmax) zmax=run; run=0; } }
    if(mode==1 && zmax>=2) continue;
    u128 u=u0; int p=ph; int t=0; int done=0; int w1=-1;
    if(u<2||u==EN[p]) continue;      // already an ending
    if((int)(u&31)==V[p] || (int)(u&31)==W[p]) continue; // start only from fully peeled states
    while(!done && t<4000){
      u=G(u,Q[p]); p=(p+1)%6; t++;
      if(u<2||u==(u128)EN[p]){ w1=0; done=1; break; }
      if((int)(u&31)==V[p]){ u>>=5; p=(p+2)%6; w1=wid(u); done=1; }
      else if((int)(u&31)==W[p]){ u>>=5; p=(p+3)%6; w1=wid(u); done=1; }
    }
    if(!done){ printf("NO EVENT ph %d u %llu\n",ph,u0); continue; }
    int d=w1-n; if(d>maxd[z2]){maxd[z2]=d;arg[z2]=u0;argp[z2]=ph;}
  }
  for(int z=0;z<64;z++) if(maxd[z]>-99) printf("zeros in runs>=2: %2d  max (width after next lock - width) = %3d  at phase %d u=%llu\n",z,maxd[z],argp[z],arg[z]);
  return 0;
}
