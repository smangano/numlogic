// Do rows whose bits have all been "used" climb like fresh rows?  (table 1494; test of the missing lemma of
// notes/1494-budget.md, Section 4)
//   used row  : F^n(x) for a uniformly random n-bit input x  (by tick n every original bit has been dropped)
//   fresh row : a uniformly random row of the same width
// For both, the largest width reached during the next H ticks, minus the width at the start.
//   gcc -O3 -o usedrows usedrows.c && ./usedrows N SAMPLES H SEED        e.g. ./usedrows 96 500000 1500 1   (4 min)
// Prints, for each climb h, the number of used and of fresh rows that climb at least h.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static uint64_t s[2];
static inline uint64_t rnd(void){ uint64_t a=s[0], b=s[1]; s[0]=b; a^=a<<23; s[1]=a^b^(a>>17)^(b>>26); return s[1]+b; }
static inline int blen(u128 x){ uint64_t hi=(uint64_t)(x>>64), lo=(uint64_t)x; return hi? 128-__builtin_clzll(hi) : (lo? 64-__builtin_clzll(lo):0); }
static inline u128 F(u128 x){
    u128 y=0; int q=0, i=0, n=blen(x);
    while(i<n || q){ int b=(int)((x>>i)&1); int o = q? 1-b : b; y |= (u128)o<<i; q = o? (q+1)%3 : 0; i++; }
    return y>>1;
}
static inline u128 rndrow(int w){            // uniformly random row of exactly w bits
    u128 r = ((u128)rnd()<<64) | rnd();
    if (w < 128) r &= (((u128)1<<w)-1);
    return r | ((u128)1<<(w-1));
}
static long overflow=0;      // rows that came within 6 bits of the 128-bit word (their run is cut short)
static int climb(u128 x, int H){
    int w0=blen(x), best=0;
    for(int t=0;t<H && x;t++){ x=F(x); int w=blen(x); if(w>122){ overflow++; break; } int d=w-w0; if(d>best) best=d; }
    return best;
}
int main(int argc,char**argv){
    int n=atoi(argv[1]); long N=atol(argv[2]); int H=atoi(argv[3]); s[0]=0x9E3779B97F4A7C15ULL^(uint64_t)atol(argv[4]); s[1]=0xD1B54A32D192ED03ULL;
    for(int i=0;i<20;i++) rnd();
    static long cu[128], cf[128]; long used=0; double wsum=0;
    for(long k=0;k<N;k++){
        u128 x=rndrow(n);
        int ok=1;
        for(int t=0;t<n;t++){ x=F(x); if(blen(x)>122){ overflow++; ok=0; break; } }
        int w=blen(x); if(!ok || w<8) continue;
        used++; wsum+=w;
        cu[climb(x,H)]++;
        cf[climb(rndrow(w),H)]++;
    }
    printf("n=%d samples=%ld (rows of 8+ bits at tick n: %ld, mean width %.1f) horizon=%d seed=%s cut short=%ld\n", n, N, used, wsum/used, H, argv[4], overflow);
    long au=0, af=0;
    for(int h=127;h>=0;h--){ au+=cu[h]; af+=cf[h]; cu[h]=au; cf[h]=af; }
    for(int h=0;h<128;h++) if(cu[h]||cf[h]) printf("climb >= %2d: used %9ld  fresh %9ld\n", h, cu[h], cf[h]);
    return 0;
}
