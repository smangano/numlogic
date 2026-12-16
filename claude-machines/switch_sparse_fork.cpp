// Search simultaneously for the parent, A child and B child of a fork.
// See paper/switch-sparse-fork.md. The length is an output of the search.
// clang++ -O3 -std=c++17 -ftrapv switch_sparse_fork.cpp -o /tmp/sparse
// /tmp/sparse 58 10 > /tmp/rows    # local maximum at most 10
// /tmp/sparse 58 38 > /tmp/costs   # combined cost at most 38
#include <cstdio>
#include <cstdlib>

using I = long long;
static I pow3[38], nodes, hits;
static int firstWidth, bound, S, deepest, total;
static constexpr int capacity = 600;
static int word[capacity];
static I tick(I x) { return (x&1) ? (3*x+1)/2 : x/2; }

// h = T^m(current start), emitted = ones appended since this arm began.
// The actual observation length m=2*n is still unknown.
struct State { I h; int emitted; };

template<bool odd, bool shorter, class Next>
static inline void step(int i, int rem, State x, int p, int q, Next next) {
    const I H = x.h;
    const int s = rem+x.emitted;
    if (s<1 || s>35) std::abort();
    const I D = pow3[s];
    const int C = odd ? 2 : 4;
    if (H<=0 || H>C*D+6 || H%3==0) return;
    if (!odd && i==0 && !(H<=4*D/3+5 || H>=32*D/9-2)) return;
    if (!odd && i==0 && s>=3 && H%3!=2) return;

    int wire = (odd ? tick(H) : tick(tick(H)))&1;
    if (i==0 && shorter) wire^=1;
    if (i==1 && !shorter) {
        if (wire) return;
        wire=1;
    }
    // B emits its child's pair i. A emits a bridge, then its child's
    // pair i-1. A's bridge contains either zero or one odd input.
    const int index = i-(shorter ? 0 : 1);
    const int r = H&1;
    if (odd ? (index==1 && r!=1) : (r!=(index==1))) return;
    for (int c=0; c<=wire*p; ++c) {
        if (i==1 && !shorter && !c) continue;
        I v=H+(wire-2*c)*C*pow3[s-p];
        if (v<1 || v>2*C*pow3[s-p]+6) continue;
        I t=tick(v);
        int u=t&1;
        if (odd ? (u!=(index==0)) : (index<=0 && !u)) continue;
        int out=x.emitted+r+u;
        if (out>bound+(!shorter)) continue;
        I f=tick(t);
        I d=pow3[s+r+u-p-q];
        for (int w=0; w<=q; ++w) {
            I y=f-w*C*d;
            if (y<1 || y>C*d+6 || y%3==0) continue;
            next(State{y,out});
        }
    }
}

// rem counts unread ones in the common input. numerator and scale track
// the ordinary affine numerator and 4^i modulo 3^S, respectively.
template<bool odd>
static void visit(int i, int rem, State A, State B, int bridge, I head,
                  I numerator, I scale) {
    // The optional total budget charges the shared start twice.
    if (total && 2*S+A.emitted+B.emitted-bridge>total) return;
    ++nodes;
    if (i>deepest) deepest=i;
    if (i>=capacity) std::abort(); // never silently cut off a possible width
    int k=2*i+2-odd;
    if (!rem && i>=2 && k>=firstWidth && (scale*head-numerator)%pow3[S]==0) {
        // Try closing the common input now. A still has one pair to go.
        step<odd,false>(i,0,A,odd ? bridge : 0,odd ? 0 : 1,[&](State end) {
            if (end.emitted-bridge>bound) return;
            if (total && 2*S+end.emitted-bridge+B.emitted>total) return;
            ++hits;
            std::printf("%d %d %d %d %lld ",k,S,end.emitted-bridge,B.emitted,head);
            for (int j=0; j<i; ++j) std::putchar('0'+word[j]);
            std::putchar('\n');
        });
    }
    // Continue even after trying to finish. More zero pairs may follow.
    for (int b=0; b<2; ++b) {
        int p=odd ? b : (i==1), q=odd ? (i==0) : b;
        if ((i==0 && !q) || (i==1 && !p) || p+q>rem) continue;
        word[i]=b;
        step<odd,false>(i,rem,A,p,q,[&](State a) {
            step<odd,true>(i,rem,B,p,q,[&](State z) {
                I next=pow3[p+q]*numerator+scale*(pow3[q]*p+2*q);
                visit<odd>(i+1,rem-p-q,a,z,bridge,head,next%pow3[S],4*scale%pow3[S]);
            });
        });
    }
}

int main(int argc, char** argv) {
    if (argc!=3) return 1;
    firstWidth=std::atoi(argv[1]);
    bound=std::atoi(argv[2]);
    if (firstWidth<5 || bound<2) return 1;
    if (bound>10) {
        total=bound;
        if (total<8 || total>38) return 1;
        bound=total-6; // The other child contributes at least 2 and the start at least 4.
    }
    pow3[0]=1;
    for (int i=1; i<=37; ++i) pow3[i]=3*pow3[i-1];
    for (int e=0; e<2; ++e) for (S=2; S<=(total ? (total-4)/2 : bound); ++S) {
        nodes=hits=deepest=0;
        for (I H=1; H<=(e ? 2 : 4)*pow3[S]+6; ++H) {
            if (e) visit<true>(0,S,{H,0},{H,0},H&1,H,0,1);
            else visit<false>(0,S,{H,0},{H,0},1,H,0,1);
        }
        std::fprintf(stderr,"e=%d S=%d nodes=%lld rows=%lld max_i=%d\n",e,S,nodes,hits,deepest);
    }
}
