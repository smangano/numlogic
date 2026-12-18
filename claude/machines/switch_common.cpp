// Simultaneous A and B fixed points at even widths. See paper/switch-common.md.
// Compile with -ftrapv. A completed run with empty stdout excludes common
// fixed points through the selected S_B at all even widths >= 6.
#include <cstdio>
#include <cstdlib>

using I = long long;
static I D, A, B, nodes, tests, S;
static I tick(I h) { return (h&1) ? (3*h+1)/2 : h/2; }
static I twice(I h) { return tick(tick(h)); }
static I fold(I h, I M) { return h>M+2 ? h-M : h; }

// Number of initial terms of h+j*dh that lie on the same side of M+2.
static I chunk(I h, I M, I dh, I N) {
    if (h>M+2) return N;
    I n = (M+2-h)/dh+1;
    return n<N ? n : N;
}

// x,y denote the current A,B lookaheads. H is the initial B lookahead.
// rem counts the odd inputs still due in B before it returns.
static void single(I i, I rem, I H, I x, I y) {
    ++tests;
    for (I zeros=0; ; ++i) {
#ifdef CHECK_PREFIX
        if (S==12 && i==4) { std::printf("%lld %lld %lld %lld\n",H,x,y,rem); return; }
#endif
        if (x<1 || x>A+5 || y<1 || y>B+5) return;
        int p = i==1;
        if (p && ((x&1) || x<(2*A-2)/3 || x>A+1)) return;
        int a = p ? -1 : x&1;
        int b = (twice(y)&1) ^ (i==0);
        if (p && y>B/3+1) b=-b;
        I v=x+a*(p?D:A), u=y+b*(p?B/3:B);
        if (v<=0 || u<=0 || ((v^u)&3) || (v&1)!=p) return;
        int q = (v>>1)&1;
        if (i==0 && !q) return;
        if (i>=2 && !rem && q) {
            // This is the first pair of the next B and the final pair of A.
            if (y==H && fold(twice(v),A)==(3*H+2)/4 && S<=i+1)
                std::printf("even candidate S_B=%lld k=%lld H=%lld\n",S,2*i+2,H);
            return;
        }
        rem-=p+q;
        if (rem<0) return;
        zeros = (p||q) ? 0 : zeros+1;
        if (zeros>B+5) return; // proved run bound 3^(S-1) is smaller
        x=twice(v);
        y=twice(u);
        if (q) { x=fold(x,A); y=fold(y,B); }
    }
}

// Visit all triples (H,x,y)+j*(dH,dx,dy) for 0 <= j < N together.
// Only split when the wire, the parity or a wrap can differ.
static void visit(I i, I rem, I H, I x, I y, I dH, I dx, I dy, I N) {
#ifdef CHECK_PREFIX
    if (S==12 && i==4) {
        for (I j=0; j<N; ++j)
            std::printf("%lld %lld %lld %lld\n",H+j*dH,x+j*dx,y+j*dy,rem);
        return;
    }
#endif
    if (N==1) { single(i,rem,H,x,y); return; }
    ++nodes;
    I jump=1;
    while (((jump*dx)&3) || ((jump*dy)&7)) jump*=2;
    int p = i==1;
    for (I t=0; t<jump && t<N; ++t) {
        I X=x+t*dx, Y=y+t*dy;
        int a = p ? -1 : X&1;
        int b = (twice(Y)&1) ^ (i==0);
        if (p && (H&4)==0) b=-b; // high range
        I v=X+a*(p?D:A), u=Y+b*(p?B/3:B);
        if (((v^u)&3) || (v&1)!=p) continue;
        int q=(v>>1)&1;
        if (i==0 && !q) continue;
        I left=rem-p-q;
        if (left<0) std::abort(); // never silently skip an unresolved return
        I m=(p?3:1)*(q?3:1);
        I z=twice(v), w=twice(u);
        I nx=dx*jump*m/4, ny=dy*jump*m/4;
        I R=(N-t+jump-1)/jump;
        for (I h=0; h<R; ) {
            I Z=z+h*nx, W=w+h*ny;
            I len=R-h;
            if (q) { len=chunk(Z,A,nx,len); len=chunk(W,B,ny,len); }
            visit(i+1,left,H+(t+jump*h)*dH,q?fold(Z,A):Z,q?fold(W,B):W,
                  dH*jump,nx,ny,len);
            h+=len;
        }
    }
}

int main(int argc, char** argv) {
    int bound=argc>1 ? std::atoi(argv[1]) : 30;
    if (bound<2 || bound>36) return 1;
    D=3;
    for (S=2; S<=bound; ++S) {
        D*=3; A=3*D; B=4*D; nodes=tests=0;
        for (int low=0; low<2; ++low) {
            I lo=low?1:8*B/9-2, hi=low?B/3+5:B+5;
            I r=low?2+4*(8-D%8):2;
            I step=32;
            if (S>=3) { while (r%3!=2) r+=32; step=96; }
            I H=r+((lo>r?lo-r:0)+step-1)/step*step;
            if (H<=hi) visit(0,S,H,(3*H+2)/4,H,step,step*3/4,step,(hi-H+step)/step);
        }
        std::fprintf(stderr,"S_B=%lld nodes=%lld singletons=%lld\n",S,nodes,tests);
    }
}
