// Violators of P(F^g(x)) <= P(x) for a price read by the first d scanners in series.
// usage: viol CODE d g LOBITS HIBITS weightfile maxout   (weights: 4^d*2 doubles (state,bit), then 4^d end charges)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
static int nxt[3][2], out[3][2];
static u128 tick(u128 x){ int q=0; u128 v=0; int i=0; for(;;i++){ int b=(int)((x>>i)&1); int o=out[q][b]; q=nxt[q][b]; if(i&&o) v|=((u128)1)<<(i-1); if((x>>i)<=1 && i>= 0){ if((x>>(i+1))==0){ // remaining input is zero: flush two more
            for(int j=1;j<=3;j++){ int o2=out[q][0]; q=nxt[q][0]; if(o2) v|=((u128)1)<<(i+j-1);} break; } } } return v; }
static int d; static double *W,*E;
static double price(u128 x){ int cs[16]; for(int i=0;i<d;i++) cs[i]=-1; double p=0; int n=0; while((x>>n)!=0) n++;
  for(int i=0;i<n;i++){ int b=(int)((x>>i)&1); long id=0; for(int k=0;k<d;k++) id=id*4+(cs[k]+1); p+=W[id*2+b];
    int wire=b; for(int k=0;k<d && wire>=0;k++){ int q=cs[k]; int qq=q<0?0:q; int o=out[qq][wire]; cs[k]=nxt[qq][wire]; wire = q<0 ? -1 : o; } }
  long id=0; for(int k=0;k<d;k++) id=id*4+(cs[k]+1); return p+E[id]; }
int main(int argc,char**argv){ long code=atol(argv[1]); d=atoi(argv[2]); int g=atoi(argv[3]); int lo=atoi(argv[4]), hi=atoi(argv[5]); int maxout=atoi(argv[7]);
  for(int q=0;q<3;q++)for(int b=0;b<2;b++){ int v=code%6; code/=6; nxt[q][b]=v/2; out[q][b]=v&1; }
  long S=1; for(int i=0;i<d;i++) S*=4; W=malloc(sizeof(double)*S*2); E=malloc(sizeof(double)*S);
  FILE*f=fopen(argv[6],"rb"); if(fread(W,sizeof(double),S*2,f)!=(size_t)(S*2)) return 2; if(fread(E,sizeof(double),S,f)!=(size_t)S) return 2; fclose(f);
  long nv=0; double worst=0; uint64_t worstx=0; long printed=0;
  for(int n=lo;n<=hi;n++){ uint64_t a=n? ((uint64_t)1<<(n-1)):0, b=((uint64_t)1<<n); long nvn=0; double wn=0;
    uint64_t stride = 1; 
    for(uint64_t x=a;x<b;x+=stride){ u128 y=x; for(int k=0;k<g;k++) y=tick(y); double dlt=price(y)-price(x);
      if(dlt>1e-7){ nv++; nvn++; if(dlt>wn) wn=dlt; if(dlt>worst){worst=dlt;worstx=x;} if(printed<maxout && (nvn<=maxout/(hi-lo+1)+1)){ printf("V %llu %.6f\n",(unsigned long long)x,dlt); printed++; } } }
    fprintf(stderr,"bits %d violators %ld worst %.4f\n",n,nvn,wn); }
  printf("TOTAL %ld worst %.6f at %llu\n",nv,worst,(unsigned long long)worstx); return 0; }
