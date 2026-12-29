// Table 1494.  A row that never runs out of fresh bits: top bit 1 above J = T + 64 uniformly random bits.
// Largest gain in width before the width first falls below its starting value (the excursion counted by
// ../../merged-search/merged.c for real inputs), within T ticks.  Bit-sliced, 64 rows per word.
//   gcc -O3 -fopenmp -o fuel_excursion fuel_excursion.c && ./fuel_excursion WORDS T SEED     e.g. 4000000 400 1
// Prints the number of rows with excursion >= h, and the rows still at or above the start at tick T.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <omp.h>
static inline uint64_t rnd(uint64_t*s){ uint64_t a=s[0], b=s[1]; s[0]=b; a^=a<<23; s[1]=a^b^(a>>17)^(b>>26); return s[1]+b; }
int main(int argc,char**argv){
    long W=atol(argv[1]); int T=atoi(argv[2]); long seed=atol(argv[3]); int J=T+64;
    long hist[256]={0}, alive_end=0, g1=0;
    #pragma omp parallel
    {
        uint64_t s[2]={0x9E3779B97F4A7C15ULL^(uint64_t)(seed*1000003+omp_get_thread_num()), 0xD1B54A32D192ED03ULL};
        for(int i=0;i<20;i++) rnd(s);
        int L=J+T+16; uint64_t *col=malloc(8*L), *nc=malloc(8*L);
        long h[256]={0}, ae=0, gg=0;
        #pragma omp for schedule(dynamic,64)
        for(long k=0;k<W;k++){
            int top[64], g[64], best[64]; uint64_t alive=~0ULL;
            for(int i=0;i<J;i++) col[i]=rnd(s);
            col[J]=~0ULL; int len=J+1;
            for(int j=0;j<64;j++){ top[j]=J; g[j]=0; best[j]=0; }
            for(int t=0;t<T && alive;t++){
                uint64_t q0=0,q1=0; int i=0;
                for(; i<len || (q0|q1); i++){
                    uint64_t b = i<len? col[i] : 0;
                    uint64_t o = b ^ (q0|q1);
                    uint64_t n0 = o & ~q0 & ~q1, n1 = o & q0;
                    q0=n0; q1=n1;
                    if(i>0) nc[i-1]=o;
                }
                int nl=i-1;
                uint64_t a=alive;
                while(a){ int j=__builtin_ctzll(a); a&=a-1;
                    int p=top[j];
                    int G = (p+1<nl) && ((nc[p+1]>>j)&1);
                    if(t==0 && G) gg++;
                    if(G){ top[j]=p+1; g[j]++; if(g[j]>best[j]) best[j]=g[j]; }
                    else { top[j]=p-2; g[j]-=2; if(g[j]<0) alive&=~(1ULL<<j); }
                }
                uint64_t *tmp=col; col=nc; nc=tmp; len=nl;
            }
            for(int j=0;j<64;j++) h[best[j]]++;
            ae+=__builtin_popcountll(alive);
        }
        #pragma omp critical
        { for(int i=0;i<256;i++) hist[i]+=h[i]; alive_end+=ae; g1+=gg; }
        free(col); free(nc);
    }
    long N=64*W, acc=0;
    printf("# rows=%ld T=%d fuel=%d seed=%ld  first move G: %.6f (4/7 = 0.571429)  still at or above the start at tick T: %ld\n", N,T,J,seed,(double)g1/N,alive_end);
    for(int i=255;i>=0;i--){ acc+=hist[i]; hist[i]=acc; }
    for(int i=0;i<256;i++) if(hist[i]) printf("%d %ld\n", i, hist[i]);
    return 0;
}
