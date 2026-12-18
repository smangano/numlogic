// Simultaneous A and B fixed points at odd widths. See paper/switch-common.md.
// Compile with -ftrapv. A completed run with empty stdout excludes common
// fixed points through the selected S_B at every odd width >= 5.
#include <cstdio>
#include <cstdlib>

using I = long long;
static I D, A, nodes, tests, S, p0, sign;
static I tick(I h) { return (h&1) ? (3*h+1)/2 : h/2; }
static I twice(I h) { return tick(tick(h)); }
static I initialA(I H) { return twice(H+sign*D); }

// Possible corrected A lookahead with q=0 and given p. The sign is
// unique modulo four. The caller checks the wrap threshold separately.
// -1 cannot be a corrected lookahead since it must be even.
static I corrected(I x, I p) {
    if ((x&1)==0) return ((x>>1)&1)==p ? x : -1;
    if (!p) return (x+A)%4==0 ? x+A : -1;
    return (x+A/3)%4==2 ? x+A/3 : x-A/3;
}

// x,y are the current A,B lookaheads, H is the initial B lookahead.
static void single(I i, I rem, I H, I x, I y) {
#ifdef CHECK_PREFIX
    if (S==12 && i==4) { std::printf("%lld %lld %lld %lld\n",H,x,y,rem); return; }
#endif
    if (i>500) std::abort(); // abort the entire run on a longer branch
    if (x<1 || x>A/2+6 || y<1 || y>2*D+6 || y%2) return;
    int p=(y>>1)&1;
    if (rem<p) return;
    I v=corrected(x,p);
    if (v<1) return;
    I z=twice(v), u=twice(y);
    if (rem==p && p0==p && (u==H || u+D==H || (p && u-D==H))) {
        // B could return now. A has one more block, with parities 0,p0.
        I e=corrected(z,p0);
        if (e>0 && twice(e)==initialA(H))
            std::printf("odd candidate S_B=%lld k=%lld H=%lld\n",S,2*i+3,H);
    }
    // Also allow the possibility of a later return, even when rem==p.
    if (u%2==0) single(i+1,rem-p,H,z,u);
    else {
        if (!p || y<=4*D/3+2) single(i+1,rem-p,H,z,u+D);
        if (p && y>=4*D/3+2) single(i+1,rem-p,H,z,u-D);
    }
}

// Number of j in [0,N) with h+j*dh <= b.
static I count(I h, I dh, I N, I b) {
    if (h>b) return 0;
    I n=(b-h)/dh+1;
    return n<N ? n : N;
}

// Visit triples (H,x,y)+j*(dH,dx,dy), 0 <= j < N. Split on two
// additional binary digits, then on the A and B wrap thresholds.
static void visit(I i, I rem, I H, I x, I y, I dH, I dx, I dy, I N) {
#ifdef CHECK_PREFIX
    if (S==12 && i==4) {
        for (I j=0; j<N; ++j)
            std::printf("%lld %lld %lld %lld\n",H+j*dH,x+j*dx,y+j*dy,rem);
        return;
    }
#endif
    if (N==1) { ++tests; single(i,rem,H,x,y); return; }
    ++nodes;
    if (dx%2==0 || dy%4) std::abort();
    if (y%2) return;
    int p=(y>>1)&1;
    if (rem<=p) std::abort(); // never ignore a possible return
    for (I t=0; t<4 && t<N; ++t) {
        I X=x+t*dx, Y=y+t*dy;
        I v=corrected(X,p);
        if (v==-1) continue;
        I R=(N-t+3)/4;
        I h=H+t*dH;
        if (p && (X&1)) {
            // A wraps iff X>A/3. Only retain compatible terms.
            I cut=count(X,4*dx,R,A/3);
            if (v>X) R=cut;
            else { R-=cut; h+=cut*4*dH; v+=cut*4*dx; Y+=cut*4*dy; }
            if (!R) continue;
        }
        I z=twice(v), u=twice(Y);
        I nx=dx*(p?3:1), ny=dy*(p?3:1);
        if (u%2==0) visit(i+1,rem-p,h,z,u,4*dH,nx,ny,R);
        else if (!p) visit(i+1,rem-p,h,z,u+D,4*dH,nx,ny,R);
        else {
            // For B the value 4D/3+2 permits either wrap.
            I len=count(Y,4*dy,R,4*D/3+2);
            if (len) visit(i+1,rem-p,h,z,u+D,4*dH,nx,ny,len);
            I j=count(Y,4*dy,R,4*D/3+1);
            if (j<R) visit(i+1,rem-p,h+4*j*dH,z+j*nx,u-D+j*ny,4*dH,nx,ny,R-j);
        }
    }
}

int main(int argc, char** argv) {
    int bound=argc>1 ? std::atoi(argv[1]) : 30;
    if (bound<2 || bound>36) return 1;
    D=3;
    for (S=2; S<=bound; ++S) {
        D*=3; nodes=tests=0;
        for (int low=0; low<2; ++low) {
            sign=low?1:-1;
            I lo=low?1:17*D/9-1, hi=low?D/3+6:2*D+6;
            I r=low?23:11;
            I h=r+((lo>r?lo-r:0)+23)/24*24;
            for (I H=h; H<=hi && H<h+48; H+=24) {
                p0=((H+sign*D)>>1)&1;
                A=p0?3*D:D;
                I v=H-(low?0:4*D/3);
                I a=twice(v)%2;
                I zB=v+sign*a*4*(D/9);
                I zA=initialA(H)-A/9;
                if (zB%4!=3 || zA%4!=3) continue;
                visit(1,S-2,H,twice(zA),twice(zB),48,27*(p0?3:1),108,(hi-H+48)/48);
            }
        }
        std::fprintf(stderr,"S_B=%lld nodes=%lld singletons=%lld\n",S,nodes,tests);
    }
}
