// Long random seeds for 13814 (lab frame, byte arrays): longest zero run ever seen vs the seed's own, final width, peak width.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int NX[3][2]={{1,2},{2,1},{2,0}}, OUT[3][2]={{0,0},{1,1},{0,1}};
static unsigned long long s=88172645463325252ULL;
static inline unsigned long long rnd(){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
int main(int argc,char**argv){
  int n=atoi(argv[1]); int trials=atoi(argv[2]); double dens=atof(argv[3]); int noDouble=argc>4?atoi(argv[4]):0;
  int cap=40*n+2000; unsigned char *tape=calloc(cap,1);
  int worst=0; int worstNew=0;
  for(int tr=0;tr<trials;tr++){
    memset(tape,0,cap);
    for(int i=0;i<n;i++){ tape[i]=(rnd()%1000000)<dens*1000000; if(noDouble && i>0 && !tape[i] && !tape[i-1]) tape[i]=1; }
    tape[n-1]=1; tape[0]=1;
    int g0=0,run=0; for(int i=0;i<n;i++){ if(tape[i]){ if(run>g0)g0=run; run=0;} else run++; }
    int lo=0, hi=n-1; int mx=0; int peak=n; int t;
    // widths over the last 12 ticks to detect the six-cycle
    int wh[16]; int stable=0;
    for(t=0;t<30*n+1000;t++){
      int st=0; int c=lo; 
      while(c<=hi || st!=2){ int b=tape[c]; tape[c]=OUT[st][b]; st=NX[st][b]; c++; }
      tape[lo]=0; lo++;
      while(hi<cap-1 && tape[hi+1]) hi++;
      hi=c-1; while(hi>=lo && !tape[hi]) hi--;
      if(hi<lo) break;
      int w=hi-lo+1; if(w>peak) peak=w;
      int r=0,z=0; for(int i=lo;i<=hi;i++){ if(tape[i]){ if(r>z)z=r; r=0;} else r++; }
      if(z>mx) mx=z;
      wh[t%12]=w;
      if(t>=12){ int ok=1; for(int k=0;k<6;k++) if(wh[(t-k)%12]!=wh[(t-k-6+12)%12]) ok=0; if(ok) stable++; else stable=0; if(stable>60+n/4) break; }
      if(hi>cap-8){ printf("overflow\n"); break; }
    }
    if(mx-g0>worst) worst=mx-g0;
    if(mx>worstNew) worstNew=mx;
    if(tr<6) printf("  n=%d g0=%d: longest zero run later %d, peak width %d, last width %d, ticks %d\n",n,g0,mx,peak,hi-lo+1,t);
  }
  printf("n=%d density %.2f noDouble=%d trials %d: max (later zero run - g0) = %d, max later zero run = %d\n",n,dens,noDouble,trials,worst,worstNew);
  return 0;
}
