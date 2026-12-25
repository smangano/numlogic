// order_levels.c - cycle lengths of the scan of machine 1494 (start state A, B or C) on n-bit words.
// A tree automorphism of finite order N has all cycles of length dividing N on every level,
// so the longest cycle on level n is a lower bound for the order.  Usage: ./order_levels nmax
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32;
static inline u32 scan(u32 x,int q,int n){ u32 y=0; for(int i=0;i<n;i++){ int b=(x>>i)&1,o; if(q==0){o=b;q=b?1:0;} else if(q==1){o=b^1;q=o?2:0;} else {o=b^1;q=0;} y|=(u32)o<<i; } return y; }
int main(int c,char**v){ int nmax=atoi(v[1]);
  for(int n=2;n<=nmax;n+=2){ printf("n=%2d",n);
    for(int q0=0;q0<3;q0++){ u32 N=1u<<n; unsigned char*seen=calloc(N,1); long best=0,cycles=0;
      for(u32 s=0;s<N;s++) if(!seen[s]){ long len=0; u32 x=s; do{ seen[x]=1; x=scan(x,q0,n); len++; }while(x!=s); cycles++; if(len>best) best=len; }
      printf("  start %c: longest cycle %ld, cycles %ld",'A'+q0,best,cycles); free(seen); }
    printf("\n"); fflush(stdout); }
  return 0; }
