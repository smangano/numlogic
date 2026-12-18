#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define M 4096
static unsigned char x[M],y[M],p[M];
static int step(int n){ /* returns new width */
  p[0]=0; 
  for(int i=1;i<=n+1;i++){
    int a = x[i-1] & !p[i-1];
    int b = (i>=2) ? (!x[i-1] & x[i-2] & !p[i-2]) : 0;
    p[i]=a|b;
  }
  int w=0;
  for(int i=0;i<=n;i++){ int xi1 = (i+1<n)?x[i+1]:0; y[i]=xi1^p[i+1]; if(y[i]) w=i+1; }
  memset(x,0,n+2); memcpy(x,y,w); return w;
}
static unsigned long long s=88172645463325252ULL;
static unsigned long long rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
int main(int argc,char**argv){
  if(argc>1 && !strcmp(argv[1],"test")){ memset(x,0,M); x[0]=1;x[1]=1;x[3]=1; int n=4;
    for(int t=0;t<4;t++){ unsigned v=0; for(int i=0;i<n;i++) v|=x[i]<<i; printf("%u ",v); n=step(n);} printf("\n"); return 0; }
  int w0=atoi(argv[1]), seeds=atoi(argv[2]), mult=atoi(argv[3]);
  /* for deadlines w0*(1+k), k=0..3: max net gain between two times >= deadline */
  int best[4]={0,0,0,0}; long hist=0;
  for(int sd=0;sd<seeds;sd++){
    memset(x,0,M); for(int i=0;i<w0-1;i++) x[i]=rnd()&1; x[w0-1]=1; int n=w0;
    int mn[4]; for(int k=0;k<4;k++) mn[k]=1<<30;
    int T=mult*w0;
    for(int t=0;t<=T && n>0 && n<M-4;t++){
      for(int k=0;k<4;k++) if(t>=w0*(1+k)){ if(n<mn[k]) mn[k]=n; if(n-mn[k]>best[k]) best[k]=n-mn[k]; }
      n=step(n);
    }
  }
  printf("w=%d seeds=%d T=%dw  max net gain after deadline w,2w,3w,4w: %d %d %d %d\n",w0,seeds,mult,best[0],best[1],best[2],best[3]);
}
