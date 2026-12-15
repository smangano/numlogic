// resid.c - count the distinct leftovers of low words.  Usage: ./resid n N < codes
// For each machine code on stdin and each m<=N: the number of distinct maps
// h -> F^m(u + 2^m h) over the 2^m low words u, told apart on h < 256.
// Also reports whether F is affine over the two-element field on inputs below 4096.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
static int n,nx[8][2],ou[8][2],quiet[8];
static u128 step(u128 x){ int q=0,i=0; u128 y=0; for(;;){ if((x>>i)==0&&quiet[q]) break; if(i>=120) return ~(u128)0; int b=(x>>i)&1; if(ou[q][b]&&i>0) y|=(u128)1<<(i-1); q=nx[q][b]; i++; } return y; }
static int cmp(const void*a,const void*b){ u64 x=*(u64*)a,y=*(u64*)b; return x<y?-1:x>y; }
int main(int c,char**v){ n=atoi(v[1]); int N=atoi(v[2]); long code0;
  u64 *hs=malloc(sizeof(u64)<<N);
  while(scanf("%ld",&code0)==1){ long code=code0;
    for(int q=0;q<n;q++)for(int b=0;b<2;b++){int t=code%(2*n);code/=2*n;nx[q][b]=t/2;ou[q][b]=t&1;}
    for(int q=0;q<n;q++){int t=q,ok=1;for(int i=0;i<2*n;i++){if(ou[t][0])ok=0;t=nx[t][0];}quiet[q]=ok;}
    int aff=1; u128 f0=step(0); for(u128 x=1;x<4096&&aff;x+=37) for(u128 y=1;y<4096;y+=101) if((step(x^y)^step(x)^step(y)^f0)!=0){aff=0;break;}
    printf("%ld %s",code0,aff?"affine":"-");
    for(int m=2;m<=N;m+=2){ for(u64 u=0;u<(1ULL<<m);u++){ u64 h=1469598103934665603ULL;
        for(u64 hh=0;hh<256;hh++){ u128 x=u+((u128)hh<<m); for(int t=0;t<m;t++) x=step(x); u64 lo=(u64)x,hi=(u64)(x>>64); h=(h^lo)*1099511628211ULL; h=(h^hi)*1099511628211ULL; h^=h>>29; } hs[u]=h; }
      qsort(hs,1ULL<<m,8,cmp); long d=1; for(u64 i=1;i<(1ULL<<m);i++) if(hs[i]!=hs[i-1]) d++; printf(" %ld",d); }
    printf("\n"); fflush(stdout); }
  return 0; }
