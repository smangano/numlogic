// drift.c - growth frequency of machine 1494 on uniform random inputs, 64 runs bit-sliced.
// Row t lives in columns t.. ; scan from column t in state A; column t is then dropped.
// Usage: ./drift n seed    (n input bits per run, n-64 ticks)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static u64 s[2];
static inline u64 rnd(void){ u64 s1=s[0],s0=s[1]; s[0]=s0; s1^=s1<<23; s[1]=s1^s0^(s1>>17)^(s0>>26); return s[1]+s0; }
int main(int c,char**v){ long n=atol(v[1]); s[0]=0x9E3779B97F4A7C15ULL^atoll(v[2]); s[1]=0xD1B54A32D192ED03ULL+atoll(v[2]); for(int i=0;i<20;i++) rnd();
  long cap=2*n+1000; u64*bits=calloc(cap,sizeof(u64)); for(long j=0;j<n-1;j++) bits[j]=rnd(); bits[n-1]=~0ULL;
  long top[64]; for(int i=0;i<64;i++) top[i]=n-1;  // column of the top one
  long maxtop=n-1; long G=0,S=0; long T=n-64;
  u64*gw=calloc(T+1,sizeof(u64));
  long pat[81]; memset(pat,0,sizeof pat); int hist[64]; memset(hist,0,sizeof hist); // last 4 moves per slice
  long gt[8]; memset(gt,0,sizeof gt); long cnt_first[16][2]; memset(cnt_first,0,sizeof cnt_first);
  for(long t=0;t<T;t++){
    u64 sB=0,sC=0; long end=maxtop+3;
    for(long j=t;j<end;j++){ u64 b=bits[j]; u64 nz=sB|sC; u64 out=b^nz; u64 nB=~nz&b; u64 nC=sB&~b; bits[j]=out; sB=nB; sC=nC; }
    bits[t]=0;
    for(int i=0;i<64;i++){ long tp=top[i]; int g=(bits[tp+2]>>i)&1; if(g){ top[i]=tp+2; G++; if(top[i]>maxtop) maxtop=top[i]; } else { top[i]=tp-1; S++; }
      if(g) gw[t]|=1ULL<<i;
      if(t<16) cnt_first[t][g]++;
      hist[i]=((hist[i]<<1)|g)&15; if(t>=1000) pat[hist[i]]++; }
  }
  printf("n=%ld ticks=%ld G=%ld S=%ld pG=%.6f drift=%.6f\n",n,T,G,S,(double)G/(G+S),(double)(G-2*S)/(G+S));
  printf("first ticks P(G_t):"); for(int t=0;t<12;t++) printf(" %.4f",(double)cnt_first[t][1]/64); printf("\n");
  long tot=0; for(int k=0;k<16;k++) tot+=pat[k]; printf("4-move patterns (oldest first):"); for(int k=0;k<16;k++) if(pat[k]) printf(" %c%c%c%c:%.5f",(k&8)?'G':'S',(k&4)?'G':'S',(k&2)?'G':'S',(k&1)?'G':'S',(double)pat[k]/tot); printf("\n");
  // future climb C_t = max over s >= t of (width at s) - (width at t), by a backward pass; tail of its distribution
  { static long ch[4096]; long ntot=0; for(int i=0;i<64;i++){ long C=0; for(long t=T-1;t>=1000;t--){ int g=(gw[t]>>i)&1; long v=(g?1:-2)+C; C=v>0?v:0; if(t<T-2000){ ch[C<4095?C:4095]++; ntot++; } } }
    printf("future climb tail P(C>=h):"); long acc=0; for(int h=4095;h>=0;h--){ acc+=ch[h]; if(h%4==0&&h<=60&&acc) printf(" %d:%.3e",h,(double)acc/ntot); } printf("\n"); }
  return 0; }
