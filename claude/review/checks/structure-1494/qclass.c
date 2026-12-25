// For every n-bit input of 1494: how long does it follow the periodic word Q?  At each multiple of 18 ticks, count the
// inputs still on Q and the DISTINCT rows they have become.   ./qclass N
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static const char *Q = "SGGSGGSGGGSGGGSGGG";
static inline int blen(u128 x){ uint64_t hi=(uint64_t)(x>>64), lo=(uint64_t)x; return hi? 128-__builtin_clzll(hi) : (lo? 64-__builtin_clzll(lo):0); }
static inline u128 F(u128 x){
    u128 y=0; int q=0, i=0, n=blen(x);
    while(i<n || q){ int b=(int)((x>>i)&1); int o = q? 1-b : b; y |= (u128)o<<i; q = o? (q+1)%3 : 0; i++; }
    return y>>1;
}
static int cmp(const void*a,const void*b){ u128 x=*(const u128*)a, y=*(const u128*)b; return x<y?-1:(x>y?1:0); }
#define MAXP 12
int main(int argc,char**argv){
    int n=atoi(argv[1]);
    size_t cap[MAXP]; size_t cnt[MAXP]; u128 *rows[MAXP];
    for(int j=0;j<MAXP;j++){ cap[j]=1<<16; cnt[j]=0; rows[j]=malloc(cap[j]*sizeof(u128)); }
    long best=0; uint64_t bestx=0;
    for(uint64_t x=1ULL<<(n-1); x<(1ULL<<n); x++){
        u128 r=x; int w=n; long t=0;
        for(;;){
            u128 r2=F(r); int w2=blen(r2);
            char mv = w2>w ? 'G':'S';
            if(mv!=Q[t%18]) break;
            r=r2; w=w2; t++;
            if(t%18==0){ int j=(int)(t/18)-1; if(j<MAXP){ if(cnt[j]==cap[j]){ cap[j]*=2; rows[j]=realloc(rows[j],cap[j]*sizeof(u128)); } rows[j][cnt[j]++]=r; } }
            if(t>=18*MAXP) break;
        }
        if(t>best){ best=t; bestx=x; }
    }
    printf("n=%d: longest stay %ld ticks (input 0x%llx)\n", n, best, (unsigned long long)bestx);
    for(int j=0;j<MAXP;j++){
        if(!cnt[j]) break;
        qsort(rows[j],cnt[j],sizeof(u128),cmp);
        size_t d=1; for(size_t i=1;i<cnt[j];i++) if(rows[j][i]!=rows[j][i-1]) d++;
        printf("  after %3d ticks: %10zu inputs still on Q, %8zu distinct rows\n", 18*(j+1), cnt[j], d);
    }
    return 0;
}
