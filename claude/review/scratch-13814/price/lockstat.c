// Lock intervals and top gain per interval for scanner 13814, from all (phase, remainder) starts below 2^N.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static const int NX[3][2]={{1,2},{2,1},{2,0}}, OUT[3][2]={{0,0},{1,1},{0,1}};
static const int Q[6]={0,1,0,1,1,1};
static const int V[6]={23,9,21,26,29,11}, W[6]={15,21,27,29,11,23}, EN[6]={3,5,11,13,3,3};
static inline u128 G(u128 u,int q){
  u128 r=0; int s=q; int i=0;
  while(u){ int b=u&1; if(i>0) r|=((u128)OUT[s][b])<<(i-1); s=NX[s][b]; u>>=1; i++; }
  while(s!=2){ if(i>0) r|=((u128)OUT[s][0])<<(i-1); s=NX[s][0]; i++; }
  return r;
}
static inline int wid(u128 u){int w=0; while(u){w++;u>>=1;} return w;}
static inline int tz(u128 u){ if(!u) return 0; int z=0; while(!(u&1)){z++;u>>=1;} return z;}
// longest zero run strictly inside u
static inline int zrun(u128 u){ int best=0,run=0; while(u){ if(u&1){ if(run>best)best=run; run=0;} else run++; u>>=1;} return best; }
int main(int argc,char**argv){
  int N=atoi(argv[1]);
  static long long hist[80][80]; memset(hist,0,sizeof hist); // [interval][gain+20]
  long long byz[12][80]; memset(byz,0,sizeof byz);           // [max zero run at interval start (capped)][interval]
  int maxint=0; unsigned long long argu=0; int argp=0;
  long long nint=0;
  for(int ph=0;ph<6;ph++) for(unsigned long long u0=2;u0<(1ULL<<N);u0++){
    u128 u=u0; int p=ph; 
    // peel
    for(;;){ if((int)(u&31)==V[p]){u>>=5;p=(p+2)%6;} else if((int)(u&31)==W[p]){u>>=5;p=(p+3)%6;} else break; }
    int started=0; int t=0; int last=0; int w_at=wid(u); int z_at=zrun(u);
    while(t<3000){
      if(u<2||u==(u128)EN[p]) break;
      u=G(u,Q[p]); p=(p+1)%6; t++;
      int locked=0; int wbefore=wid(u);
      for(;;){ if((int)(u&31)==V[p]){u>>=5;p=(p+2)%6;locked++;} else if((int)(u&31)==W[p]){u>>=5;p=(p+3)%6;locked++;} else break; }
      if(locked){
        if(started){
          int iv=t-last; int gain=wbefore-w_at; // top gain during the interval (remainder width before peel minus width after previous lock)
          if(iv<80 && gain+20>=0 && gain+20<80) hist[iv][gain+20]++;
          int zc=z_at>11?11:z_at; if(iv<80) byz[zc][iv]++;
          if(z_at<=1 && iv>maxint){maxint=iv;argu=u0;argp=ph;}
          nint++;
        }
        started=1; last=t; w_at=wid(u); z_at=zrun(u);
      }
    }
  }
  printf("intervals counted: %lld\n",nint);
  printf("interval: count  [min gain .. max gain]  (gain = remainder growth during the interval before the 5-bit cut)\n");
  for(int iv=0;iv<80;iv++){ long long c=0; int lo=99,hi=-99; for(int g=0;g<80;g++) if(hist[iv][g]){c+=hist[iv][g]; if(g-20<lo)lo=g-20; if(g-20>hi)hi=g-20;} if(c) printf("  %2d: %10lld  [%d .. %d]\n",iv,c,lo,hi); }
  printf("longest interval by longest zero run in the remainder at the interval start:\n");
  for(int z=0;z<12;z++){ int mx=0; long long c=0; for(int iv=0;iv<80;iv++) if(byz[z][iv]){mx=iv;c+=byz[z][iv];} if(c) printf("  zero run %2d%s: %10lld intervals, longest %d\n",z,z==11?"+":"",c,mx); }
  printf("longest interval with zero runs <= 1: %d at phase %d u=%llu\n",maxint,argp,argu);
  return 0;
}
