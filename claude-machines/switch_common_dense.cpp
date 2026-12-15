// Complement the count-bounded searches with a direct finite-width check.
// clang++ -std=c++17 -O3 switch_common_dense.cpp -o /tmp/dense
// /tmp/dense 5 90 37     # exclude B fixed points with S_B >= 37
// /tmp/dense 5 33 2      # positive control at smaller widths
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>

using U = __uint128_t;
using Count = std::uint64_t;
static U tick(U x) { return x&1 ? (3*x+1)>>1 : x>>1; }
static std::string decimal(U x) {
    if (x<10) return std::to_string(unsigned(x));
    return decimal(x/10) + char('0'+x%10);
}

struct Table {
    static constexpr int bits = 10;
    unsigned slope[1<<bits], base[1<<bits];
    Table() {
        for (int i=0; i<(1<<bits); ++i) {
            U x=i;
            unsigned s=1;
            for (int j=0; j<bits; ++j) {
                if (x&1) s*=3;
                x=tick(x);
            }
            slope[i]=s;
            base[i]=unsigned(x);
        }
    }
    // Only the bottom k+1-n bits are used. Overflow of unsigned
    // intermediates cannot affect them, since each tick loses one bit.
    U at(U x, int n) const {
        for (; n>=bits; n-=bits) {
            unsigned t=x&((1<<bits)-1);
            x=(x>>bits)*slope[t]+base[t];
        }
        while (n--) x=tick(x);
        return x;
    }
};
static const Table table;

struct Search {
    int k, period, minimum;
    U Q, mask, coeff[100];
    Count tested=0, passing=0, fixed=0, common=0;
    Search(int width,int bound) : k(width), period(k-2+(k&1)), minimum(bound),
        Q(U(1)<<k), mask(Q-1) {
        const U inv=(~U(0))/3*2+1;
        if (inv*3!=1) std::abort();
        U v=U(-1);
        for (int j=0; j<100; ++j) coeff[j]=v*=inv;
    }
    bool guard(U x) const { return (x&1) && 3*x+1>=2*Q; }
    U pair(U x, unsigned a) const {
        return tick((tick(x)+a*(Q/2))&mask)&mask;
    }
    void check(U x, int s) {
        ++tested;
        x &= mask;
        if (guard(x) || (!guard(pair(x,0)) && !guard(pair(x,1)))) return;
        unsigned a=table.at(x,k)&1;
        U y=pair(x,a);
        if (!guard(y) || (table.at(y,k)&1)) return;
        ++passing;
        U z=pair(x,1-a);
        for (int i=2; i<period; i+=2) {
            // A periodic B path repeats the two parities at this pair after
            // period ticks. At most k-1 future input positions can be read.
            U h=table.at(z,period);
            if (((h^z)&((1<<(k-period))-1))!=0) return;
            for (int j=period; j<k; ++j) h=tick(h);
            z=pair(z,guard(z) ? 1 : h&1);
        }
        if (z!=x) return;
        ++fixed;
        for (int i=2; i<period+2; i+=2) y=pair(y,guard(y) ? 1 : table.at(y,k)&1);
        if (y==x) ++common;
        std::printf("%d %s %d %s\n",k,decimal(x).c_str(),s,y==x?"both":"B");
    }
    // Append optional odd inputs at j, j+2, ... below the B period.
    void fill(U x, int s, int j) {
        if (s+(period-j+1)/2<minimum) return;
        if (j>=period) {
            // Complete the k-bit parity word by repeating the beginning.
            if (k%2==0) x+=coeff[s]<<(period+1);
            else if (x&1) x+=coeff[s]<<period;
            check(x,s);
            return;
        }
        fill(x,s,j+2);
        fill(x+(coeff[s]<<j),s+1,j+2);
    }
    void run() {
        // P1=P2=1. At even k all other even slots are zero.
        // At odd k all other odd slots are zero, and P0 is free.
        fill((coeff[0]<<1)+(coeff[1]<<2),2,(k&1)?4:3);
        if (k&1) fill(coeff[0]+(coeff[1]<<1)+(coeff[2]<<2),3,4);
        std::fprintf(stderr,"%d %llu %llu %llu %llu\n",k,
            (unsigned long long)tested,(unsigned long long)passing,
            (unsigned long long)fixed,(unsigned long long)common);
    }
};

int main(int argc,char** argv) {
    if (argc!=4) return 1;
    int first=std::atoi(argv[1]), last=std::atoi(argv[2]), bound=std::atoi(argv[3]);
    if (first<5 || last>96 || first>last || bound<2) return 1;
    for (int k=first; k<=last; ++k) Search(k,bound).run();
}
