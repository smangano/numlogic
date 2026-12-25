// ring.c - cycles of period dividing p of machine 1494, through the one-way cellular automaton on a ring of p cells.
// Cell t at time j holds (B,R) = (bit j of row t, scanner state after column j on tick t).
// B' = B[t+1] xor [R != A],  R' = B[t+1] * (R+1) mod 3.   Start: B = parity bit o_t, R = o_t (state B if the bit is 1).
// A parity word o of length p is the parity word of a natural-number cycle iff the ring reaches all zero; the death time is the width.
// Bit-sliced: 64 parity words per batch.  Usage: ./ring p [maxsteps]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
int main(int c,char**v){ int p=atoi(v[1]); long maxs=c>2?atol(v[2]):1L<<20;
  u64 nb=(p>6)?(1ULL<<(p-6)):1; long dying=0, capped=0, maxdeath=0; u64 argmax=0;
  static long hist[1<<16]; 
  for(u64 hb=0;hb<nb;hb++){
    u64 B[40],r1[40],r2[40],sB[40],s1[40],s2[40];
    for(int t=0;t<p;t++){ u64 w;
      if(t<6){ static const u64 pat[6]={0xAAAAAAAAAAAAAAAAULL,0xCCCCCCCCCCCCCCCCULL,0xF0F0F0F0F0F0F0F0ULL,0xFF00FF00FF00FF00ULL,0xFFFF0000FFFF0000ULL,0xFFFFFFFF00000000ULL}; w=pat[t]; }
      else w=((hb>>(t-6))&1)?~0ULL:0ULL;
      B[t]=w; r1[t]=w; r2[t]=0; }
    u64 valid = (p>=6)?~0ULL:((1ULL<<(1<<p))-1);
    u64 done=~valid, died=0; long snapat=1; 
    memcpy(sB,B,sizeof B); memcpy(s1,r1,sizeof r1); memcpy(s2,r2,sizeof r2);
    long j=0; long dtime[64]; for(int i=0;i<64;i++) dtime[i]=-1;
    while(~done && j<maxs){
      u64 b0=B[0];
      for(int t=0;t<p;t++){ u64 bn=(t==p-1)?b0:B[t+1]; u64 nz=r1[t]|r2[t];
        u64 nB=bn^nz; u64 n1=bn&~nz; u64 n2=bn&r1[t]; B[t]=nB; r1[t]=n1; r2[t]=n2; }
      j++;
      u64 any=0; for(int t=0;t<p;t++) any|=B[t]|r1[t]|r2[t];
      u64 nd=~any&~done; if(nd){ for(int i=0;i<64;i++) if((nd>>i)&1) dtime[i]=j; died|=nd; done|=nd; }
      u64 eq=~0ULL; for(int t=0;t<p;t++) eq&=~((B[t]^sB[t])|(r1[t]^s1[t])|(r2[t]^s2[t]));
      done|=eq;
      if(j==snapat){ snapat*=2; memcpy(sB,B,sizeof B); memcpy(s1,r1,sizeof r1); memcpy(s2,r2,sizeof r2); }
    }
    if(~done) capped+=__builtin_popcountll(~done);
    for(int i=0;i<64;i++) if(dtime[i]>=0){ dying++; if(dtime[i]<(1<<16)) hist[dtime[i]]++; if(dtime[i]>maxdeath){maxdeath=dtime[i]; argmax=(hb<<6)|i;} 
      if(c>3){ u64 o=(hb<<6)|i; printf("D %ld ",dtime[i]); for(int t=0;t<p;t++) putchar('0'+(int)((o>>t)&1)); putchar('\n'); } }
  }
  printf("p=%d dying parity words %ld (incl. zero word and rotations), capped %ld, max death time %ld at word ",p,dying,capped,maxdeath);
  for(int t=0;t<p;t++) putchar('0'+(int)((argmax>>t)&1)); putchar('\n');
  if(c<=3){ printf("death-time histogram:"); for(int d=0;d<(1<<16);d++) if(hist[d]) printf(" %d:%ld",d,hist[d]); printf("\n"); }
  return 0; }
