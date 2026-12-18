// cycles.c - all 2-adic cycles of an invertible drop-low-wire machine, by observation word.
// Usage: ./cycles n code K [k0]
// The machine must be invertible (in each state the two input bits give different outputs).
// Then x -> (low wire of x, F x, F^2 x, ...) is a bijection of bit streams, so each word o of
// period k is the low-wire history of exactly one stream x with F^k x = x.  We compute NB
// wires of x for every primitive necklace o of length k <= K and sort by wires NB/2..NB-1:
// all false (candidate finite input, printed in hex for an independent check), all true, or neither.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
#define NW 8
#define NB (64*NW)
static int n,nx[8][2],ou[8][2],inx[8][2],inb[8][2];
static unsigned char bits[NB+1], tmp[NB+1];
int main(int c,char**v){ n=atoi(v[1]); long code=atol(v[2]); int K=atoi(v[3]); int k0=c>4?atoi(v[4]):1;
  for(int q=0;q<n;q++)for(int b=0;b<2;b++){int t=code%(2*n);code/=2*n;nx[q][b]=t/2;ou[q][b]=t&1;}
  for(int q=0;q<n;q++){ if(ou[q][0]==ou[q][1]){printf("not invertible\n");return 1;} for(int b=0;b<2;b++){inx[q][ou[q][b]]=nx[q][b];inb[q][ou[q][b]]=b;} }
  for(int k=k0;k<=K;k++){ long fin=0,ones=0,other=0,neck=0;
    for(u64 o=0;o<(1ULL<<k);o++){
      int ok=1; u64 r=o; for(int i=1;i<k;i++){ r=((r>>1)|((r&1)<<(k-1))); if(r<=o){ok=0;break;} } if(!ok&&k>1) continue; neck++;
      memset(bits,0,sizeof bits);
      for(int it=0;it<NB/k+2;it++) for(int i=k-1;i>=0;i--){ int oi=(o>>i)&1;
        // x = ginv( g + 2x ): feed g, then bits[0..NB-2]
        int q=0; int y=ou[0][oi]; for(int j=0;j<NB;j++){ int b=inb[q][y]; q=inx[q][y]; y=bits[j]; tmp[j]=b; } memcpy(bits,tmp,NB); }
      int z=1,a=1; for(int j=NB/2;j<NB;j++){ if(bits[j]) z=0; else a=0; }
      if(z){ fin++; printf("  period %d candidate 0x",k); int top=NB/2-1; while(top>0&&!bits[top]) top--; top=(top/4)*4+3; for(int j=top;j>=0;j-=4) printf("%x",bits[j]*8+bits[j-1]*4+bits[j-2]*2+bits[j-3]); printf("\n"); }
      else if(a) ones++; else other++; }
    printf("k=%2d necklaces %7ld  finite %ld  true tail %ld  other %ld\n",k,neck,fin,ones,other); fflush(stdout); }
  return 0; }
