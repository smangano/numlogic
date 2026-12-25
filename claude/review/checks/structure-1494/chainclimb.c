// Largest climb of an infinitely wide random row of table 1494 (exact chain of the top; note 1494-budget.md, Section 2).
// Known top H; at every tick the scan writes l ones and a zero just below H (l geometric, P(l) = 2^-(l+1)) and arrives
// at the bottom of H in state l mod 3.  Fresh bits never run out, so this is the row "with unlimited input".
//   gcc -O3 -o chainclimb chainclimb.c && ./chainclimb SAMPLES BURN H SEED      e.g. ./chainclimb 1500000 60 300 1   (26 min)
// BURN ticks are run first (BURN = 0: the row starts fresh); then the largest width during the next H ticks, minus the
// width at that moment, is recorded.  Prints, for each climb h, the number of samples that climb at least h, and the
// share of growth ticks after the burn-in.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define SIZE 16384
#define START 12000
static uint64_t s[2];
static inline uint64_t rnd(void){ uint64_t a=s[0], b=s[1]; s[0]=b; a^=a<<23; s[1]=a^b^(a>>17)^(b>>26); return s[1]+b; }
static unsigned char B[SIZE];
int main(int argc,char**argv){
    long N=atol(argv[1]); int burn=atoi(argv[2]), H=atoi(argv[3]);
    s[0]=0x9E3779B97F4A7C15ULL^(uint64_t)atol(argv[4]); s[1]=0xD1B54A32D192ED03ULL;
    for(int i=0;i<20;i++) rnd();
    static long cnt[256]; long grow=0, ticks=0, skipped=0;
    for(long k=0;k<N;k++){
        memset(B,0,SIZE);
        int lo=START, top=START, top0=0, best=0, bad=0;
        B[top]=1;
        for(int t=0;t<burn+H;t++){
            if(t==burn) top0=top;
            int l=0; while(rnd()&1) l++;
            if(lo-l-2<8 || top+4>=SIZE){ bad=1; break; }
            int q=l%3, i;
            for(i=lo;i<=top;i++){ int b=B[i]; int o=q? 1-b : b; B[i]=o; q=o? (q+1)%3 : 0; }
            int g=0;
            while(q){ B[i]=1; q=(q+1)%3; i++; g=1; }            // zeros above the top read in state B or C become ones
            for(int j=1;j<=l;j++) B[lo-j]=1;                    // the revealed bits first: the new top can be one of them
            B[lo-l-1]=0; lo-=l+1;
            if(g || B[top]) { while(B[top+1]) top++; } else { top--; while(!B[top]) top--; }
            if(t>=burn){ int h=(top-top0)-(t-burn+1); if(h>best) best=h; ticks++; grow+=(B[top]&&g)?1:0; }
        }
        if(bad){ skipped++; continue; }
        cnt[best]++;
    }
    printf("samples=%ld burn=%d horizon=%d seed=%s skipped=%ld share of growth ticks after burn-in=%.5f\n", N, burn, H, argv[4], skipped, (double)grow/ticks);
    long a=0; for(int h=255;h>=0;h--){ a+=cnt[h]; cnt[h]=a; }
    for(int h=0;h<256;h++) if(cnt[h]) printf("climb >= %2d: %9ld\n", h, cnt[h]);
    return 0;
}
