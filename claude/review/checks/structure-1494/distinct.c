// Number of distinct rows F^T(x) over all n-bit inputs x of 1494, for T = 0, 1, 2, ...   ./distinct N TMAX
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static inline int blen(u128 x){ uint64_t hi=(uint64_t)(x>>64), lo=(uint64_t)x; return hi? 128-__builtin_clzll(hi) : (lo? 64-__builtin_clzll(lo):0); }
static inline u128 F(u128 x){
    u128 y=0; int q=0, i=0, n=blen(x);
    while(i<n || q){ int b=(int)((x>>i)&1); int o = q? 1-b : b; y |= (u128)o<<i; q = o? (q+1)%3 : 0; i++; }
    return y>>1;
}
static int cmp(const void*a,const void*b){ u128 x=*(const u128*)a, y=*(const u128*)b; return x<y?-1:(x>y?1:0); }
int main(int argc,char**argv){
    int n=atoi(argv[1]), tmax=atoi(argv[2]);
    size_t m=(size_t)1<<(n-1);
    u128 *r=malloc(m*sizeof(u128));
    for(size_t i=0;i<m;i++) r[i]=(u128)(m+i);
    printf("n=%d:", n);
    for(int t=0;t<=tmax;t++){
        if(t){ for(size_t i=0;i<m;i++) r[i]=F(r[i]); }
        qsort(r,m,sizeof(u128),cmp);
        size_t d=1; for(size_t i=1;i<m;i++) if(r[i]!=r[i-1]) r[d++]=r[i];
        m=d;                                   // keep only the distinct rows: later counts are the same
        printf(" %zu", m);
    }
    printf("\n");
    return 0;
}
