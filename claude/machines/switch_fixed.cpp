// Enumerate pure fixed points of the two encounter moves over all even
// widths >= 6, by odd ticks per period. See paper/switch-fixed.md.
// c++ -O3 -std=c++17 switch_fixed.cpp -o /tmp/fixed
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using I = std::int64_t;
inline I tick(I x) { return x%2 ? (3*x+1)/2 : x/2; }
inline I twice(I x) { return tick(tick(x)); }
inline I fold(I h, I D) { return h>D+2 ? h-D : h; }
inline I even_pair(I v, I D) { return (v&2) ? fold((3*v+2)/4,D) : v/4; }

template<bool B> void check(I x,I D,int S){
    // x = h(X). At the encounter q=1 and p=0.
    I a = B ? (1-((x>>2)&1)) : x%2;
    // For B, 4 divides D and the h at an even input must be even.
    // At this first pair the ordinary control is complemented.
    I t = x + a*D;
    if ((t&3)!=2) return;
    I y = even_pair(t,D);
    // At the only odd first tick, A is forced and B is free.
    I v;
    if constexpr (B) {
        if (y%2==0) return;
        a = twice(y)%2;
        I c = a && y>D/3+1;
        v = y + (a-2*c)*(D/3);
    } else {
        if (y%2 || y<(2*D-2)/3 || y>D+1) return;
        v = y-D/3;
    }
    if (v<1 || v%2!=1) return;
    int q=(v>>1)&1;
    I z = q ? fold((9*v+5)/4,D) : (3*v+1)/4;
    int rem=S-2-q;
    I n=2, zeros=0;
    // After the last budgeted odd middle, the next odd middle
    // must belong to the first pair of the new period.
    while(rem>=0 && z>=1 && z<=D+5){
        if (B && z%2) return;
        a=B ? ((z>>2)&1) : z%2;
        t=z+a*D;
        q=(t>>1)&1;
        if(q && rem==0){
            if(z==x && n>= (B?2:3) && S<=n+1){
                std::printf("%c %d %lld %lld\n",B?'B':'A',S,(long long)n,(long long)x);
                std::fflush(stdout);
            }
            return;
        }
        rem-=q;
        zeros = q ? 0 : zeros+1;
        if(zeros>D+5)return;
        z=even_pair(t,D);
        ++n;
    }
}

template<bool B> void run(I D,int S){
    // The two interval filters derived from the compulsory ordinary successor.
    // h(X) modulo 8 is fixed separately in the low and high ranges.
    I start=B?6:(10-D%8)%8;
    for(I x=start;x<=D/3+5;x+=8)check<B>(x,D,S);
    for(I x=((8*D/9-2)/8)*8+2;x<=D+5;x+=8)check<B>(x,D,S);
}

int main(int argc,char** argv){
    int bound = argc>1 ? std::atoi(argv[1]) : 18;
    if(bound<2 || bound>24) return 1;
    I M=3;
    for(int S=2;S<=bound;++S){
        M*=3;
        run<false>(M,S);
        run<true>(4*M,S);
        std::fprintf(stderr,"Completed S=%d\n",S);
    }
}
