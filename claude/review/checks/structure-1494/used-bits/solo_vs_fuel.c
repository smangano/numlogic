// Table 1494.  Does a number alone climb higher than the numbers that begin with it?
//   solo      : the input x of exactly n bits, whole orbit (until it repeats)
//   refuelled : x written above J uniformly random bits ("fuel"), followed for T ticks; J = T + 64, so the
//               fuel never runs out.  W of 64 such rows per x, bit-sliced.
// For each x:  c0 = largest width of the solo orbit minus n;  c_r = largest gain of refuelled row r.
//   rank_solo = number of refuelled rows 1..M-1 with c_r >= c0
//   rank_ref  = number of refuelled rows 1..M-1 with c_r >= c_0'   (c_0' = gain of refuelled row 0, held out)
// If the solo continuation is "one more draw" given x, the two ranks have the same law.
//   gcc -O3 -fopenmp -o solo_vs_fuel solo_vs_fuel.c
//   ./solo_vs_fuel n SAMPLES T WORDS SEED      e.g. ./solo_vs_fuel 64 100000 400 16 1
// Output: one line per x:  c0  c0_within_T  c_ref  rank_solo  rank_ref  tau  ticks_to_repeat
//   tau = first tick at which the held-out refuelled row moves differently from x (0 if none within T)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef unsigned __int128 u128;
static inline uint64_t rnd(uint64_t*s){ uint64_t a=s[0], b=s[1]; s[0]=b; a^=a<<23; s[1]=a^b^(a>>17)^(b>>26); return s[1]+b; }
static inline int blen(u128 x){ uint64_t hi=(uint64_t)(x>>64), lo=(uint64_t)x; return hi? 128-__builtin_clzll(hi) : (lo? 64-__builtin_clzll(lo):0); }
static inline u128 F(u128 x){
    u128 y=0; int q=0, i=0, n=blen(x);
    while(i<n || q){ int b=(int)((x>>i)&1); int o = q? 1-b : b; y |= (u128)o<<i; q = o? (q+1)%3 : 0; i++; }
    return y>>1;
}
#define CAP 200000
int main(int argc,char**argv){
    int n=atoi(argv[1]); long N=atol(argv[2]); int T=atoi(argv[3]); int W=atoi(argv[4]); long seed=atol(argv[5]);
    int J=T+64, M=64*W;
    int *out=malloc(sizeof(int)*7*N);
    #pragma omp parallel
    {
        uint64_t s[2]={0x9E3779B97F4A7C15ULL^(uint64_t)(seed*1000003+omp_get_thread_num()), 0xD1B54A32D192ED03ULL};
        for(int i=0;i<20;i++) rnd(s);
        int L=n+J+T+8;
        uint64_t *col=malloc(8*L), *nc=malloc(8*L);
        char *mv=malloc(T+1);
        #pragma omp for schedule(dynamic,16)
        for(long k=0;k<N;k++){
            u128 x = ((u128)rnd(s)<<64)|rnd(s);
            if(n<128) x &= (((u128)1<<n)-1);
            x |= (u128)1<<(n-1);
            // solo: whole orbit, Brent cycle detection
            int c0=0, c0T=0, over=0; long steps=0;
            { u128 y=x, save=x; long pw=1, lam=0; int w0=n;
              while(steps<CAP){
                  u128 z=F(y); int w=blen(z), wy=blen(y);
                  if(steps<T) mv[steps] = (w==wy+1);
                  y=z; steps++;
                  if(w>122){ over=1; break; }
                  if(w-w0>c0) c0=w-w0;
                  if(steps<=T && w-w0>c0T) c0T=w-w0;
                  if(y==0) break;
                  lam++; if(y==save) break;
                  if(lam==pw){ save=y; pw*=2; lam=0; }
              }
              // moves after reaching 0 or stopping: fill with 2 (never equal)
              for(long t=steps;t<T;t++) mv[t]=2;
            }
            if(over) c0=999;
            int rs=0, rr=0, cref=0, tau=0;
            for(int wd=0; wd<W; wd++){
                int top[64], g[64], best[64];
                for(int i=0;i<J;i++) col[i]=rnd(s);
                for(int i=0;i<n;i++) col[J+i] = ((x>>i)&1)? ~0ULL : 0ULL;
                int len=J+n;                       // columns 0..len-1 in use (some rows may be shorter)
                for(int j=0;j<64;j++){ top[j]=len-1; g[j]=0; best[j]=0; }
                for(int t=0;t<T;t++){
                    uint64_t q0=0,q1=0; int i=0;
                    for(; i<len || (q0|q1); i++){
                        uint64_t b = i<len? col[i] : 0;
                        uint64_t o = b ^ (q0|q1);
                        uint64_t n0 = o & ~q0 & ~q1, n1 = o & q0;
                        q0=n0; q1=n1;
                        if(i>0) nc[i-1]=o;
                    }
                    int nl=i-1;
                    for(int j=0;j<64;j++){
                        int p=top[j];
                        int G = (p+1<nl) && ((nc[p+1]>>j)&1);
                        if(G){ top[j]=p+1; g[j]++; if(g[j]>best[j]) best[j]=g[j]; }
                        else { top[j]=p-2; g[j]-=2; }
                        if(wd==0 && j==0 && !tau && G!=mv[t]) tau=t+1;
                    }
                    uint64_t *tmp=col; col=nc; nc=tmp; len=nl;
                    while(len>0 && col[len-1]==0) len--;
                }
                for(int j=0;j<64;j++){
                    if(wd==0 && j==0){ cref=best[0]; continue; }
                    if(best[j]>=c0) rs++;
                }
                // rank of the held-out row needs cref first: keep bests of word 0 for later
                if(wd==0){ for(int j=1;j<64;j++) if(best[j]>=cref) rr++; }
                else      { for(int j=0;j<64;j++) if(best[j]>=cref) rr++; }
            }
            int *o=out+7*k; o[0]=c0; o[1]=c0T; o[2]=cref; o[3]=rs; o[4]=rr; o[5]=tau; o[6]=(int)steps;
        }
        free(col); free(nc); free(mv);
    }
    printf("# n=%d samples=%ld T=%d fuel=%d rows_per_x=%d seed=%ld\n", n,N,T,J,M-1,seed);
    for(long k=0;k<N;k++){ int*o=out+7*k; printf("%d %d %d %d %d %d %d\n",o[0],o[1],o[2],o[3],o[4],o[5],o[6]); }
    return 0;
}
