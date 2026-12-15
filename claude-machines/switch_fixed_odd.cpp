// Necessary candidates for single-move fixed points at odd widths.
// See paper/switch-fixed-odd.md. Replay every printed candidate in Python.
#include <cstdio>
#include <cstdlib>

using I = long long;
static I D, start;
static int S;
static char bits[512];

static I tick(I x) { return x%2 ? (3*x+1)/2 : x/2; }
static I twice(I x) { return tick(tick(x)); }

static void emit(char move, int n) {
    std::printf("%c %d %d %lld %.*s\n", move, S, n, start, n, bits);
}

static void check_length(int i) {
    if (i>=int(sizeof bits)) {
        std::fprintf(stderr,"Increase the witness buffer and rerun\n");
        std::exit(2);
    }
}

// q=0. Record the parity of the next pair start at each index.
// A has a=h mod 2. Allow both wraps when a=p=1.
static void ordinary(int i, I h, int rem) {
    if (h<1 || h>D/2+6) return;
    check_length(i);
    if (h==start && rem==0 && i>=3) emit('A',i);
    I a=h%2, z=h+a*D;
    if (z%4==0) {
        bits[i]='0';
        ordinary(i+1,z/4,rem);
    }
    if (!rem) return;
    bits[i]='1';
    z=h+a*(D/3);
    if (z%4==2) ordinary(i+1,(3*z+2)/4,rem-1);
    z=h-D/3;
    if (a && z>0 && z%4==2) ordinary(i+1,(3*z+2)/4,rem-1);
}

// B has p fixed by h, and a=T^2(h) mod 2 until the last pair,
// when the control for the next encounter is complemented.
static void alternate(int i, I h, int rem) {
    if (h<1 || h>2*D+6 || h%2) return;
    int p=h/2%2;
    if (rem<p) return;
    check_length(i);
    bits[i]='0'+p;
    I u=twice(h);
    if (rem==p && (start==u || start==u+D || (p && start==u-D)))
        emit('B',i+1);
    if (u%2==0) alternate(i+1,u,rem-p);
    else {
        alternate(i+1,u+D,rem-p);
        if (p) alternate(i+1,u-D,rem-p);
    }
}

static void scan_b(I lo, I hi, int wrap) {
    // h is 2 mod 3, and 7 (low) or 3 (high) mod 8.
    I first=wrap ? 11 : 23;
    if (first<lo) first+=24*((lo-first+23)/24);
    for (start=first;start<=hi;start+=24) {
        I v=start-wrap*4*(D/3);
        I a=twice(v)%2;
        I z=v+(1-2*wrap)*a*4*(D/9);
        if (z>0 && z%4==3) alternate(1,twice(z),S-2);
    }
}

int main(int argc, char** argv) {
    int bound=argc>1 ? std::atoi(argv[1]) : 16;
    if (bound<2 || bound>24) return 1;
    bits[0]='1';
    D=3;
    for (S=2;S<=bound;++S) {
        D*=3;
        // q=1 at the encounter and the next start is odd.
        for (start=2*D/9-1;start<=D/3+6;++start) {
            I z=start-D/9;
            if (start%3==2 && z>0 && z%4==3) ordinary(1,twice(z),S-2);
        }
        scan_b(1,D/3+6,0);
        scan_b(17*D/9-1,2*D+6,1);
        std::fprintf(stderr,"Completed S=%d\n",S);
    }
}
