// deep.c - exhaustive orbit statistics for one machine.  Usage: ./deep n code W
// For each width w<=W: longest transient before a cycle, largest width reached minus w, and the cycles met.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static int n,nx[8][2],ou[8][2],quiet[8];
static u128 step(u128 x){ int q=0,i=0; u128 y=0; for(;;){ if((x>>i)==0&&quiet[q]) break; if(i>=120){fprintf(stderr,"overflow\n");exit(1);} int b=(x>>i)&1; if(ou[q][b]&&i>0) y|=(u128)1<<(i-1); q=nx[q][b]; i++; } return y; }
static int width(u128 x){int w=0;while(x){w++;x>>=1;}return w;}
int main(int c,char**v){ n=atoi(v[1]); long code=atol(v[2]); int W=atoi(v[3]);
  for(int q=0;q<n;q++)for(int b=0;b<2;b++){int t=code%(2*n);code/=2*n;nx[q][b]=t/2;ou[q][b]=t&1;}
  for(int q=0;q<n;q++){int t=q,ok=1;for(int i=0;i<2*n;i++){if(ou[t][0])ok=0;t=nx[t][0];}quiet[q]=ok;}
  u128 cyc[64]; int cl[64]; int nc=0;
  for(int w=1;w<=W;w++){ long maxt=0; int maxe=0; unsigned long arg=0;
    for(unsigned long x0=1UL<<(w-1); x0<(1UL<<w); x0++){
      // Brent cycle detection
      u128 tort=x0,hare=step(x0); long pw=1,lam=1; int mw=w;
      while(tort!=hare){ if(pw==lam){tort=hare;pw*=2;lam=0;} hare=step(hare); int hw=width(hare); if(hw>mw)mw=hw; lam++; if(lam>100000000){fprintf(stderr,"no cycle found from %lu\n",x0);exit(1);} }
      u128 a=x0,b=x0; for(long i=0;i<lam;i++) b=step(b); long mu=0; while(a!=b){a=step(a);b=step(b);mu++;}
      if(mu>maxt){maxt=mu;arg=x0;} if(mw-w>maxe)maxe=mw-w;
      u128 m=a,t=step(a); while(t!=a){if(t<m)m=t;t=step(t);} int f=0; for(int i=0;i<nc;i++) if(cyc[i]==m) f=1; if(!f&&nc<64){cyc[nc]=m;cl[nc]=lam;nc++;}
    }
    printf("w=%2d longest transient %6ld (from %lu) max extra width %2d cycles so far %d\n",w,maxt,arg,maxe,nc); fflush(stdout);
  }
  printf("cycles (least element:length):"); for(int i=0;i<nc;i++) printf(" %lu:%d",(unsigned long)cyc[i],cl[i]); printf("\n"); return 0; }
