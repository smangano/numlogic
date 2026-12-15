// Find paths respecting the extra guard of SmallMachineShared.Low.
// c++ -O3 -std=c++17 switch_shared.cpp -o /tmp/shared
// /tmp/shared 48 0 230297708217806 42
// The final argument bounds the number of pairs after the initial k/2.
// No vertex table is needed. Each success is replayed directly.
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
using U = std::uint64_t;
using W = __uint128_t;
constexpr U inv3 = 0xaaaaaaaaaaaaaaabULL;
template<class N> static N T(N x) { return x&1 ? (3*x+1)/2 : x/2; }

struct Search {
    int r;
    U Q, mask, start, ordinary, nodes=0;
    std::array<U,30> scale{};
    std::string path;
    Search(int k,U x):r(k/2),Q(U(1)<<k),mask(Q-1),start(x) {
        W z=x;
        U denom=1;
        for(int i=0;i<r;++i) {
            if(z&1) denom*=inv3;
            z=T(z);
            if(z&1) denom*=inv3;
            z=T(z);
            scale[i]=denom;
        }
        ordinary=U(z)&mask;
        // scale[i] is the product of the remaining odd multipliers.
        U product=1;
        z=x;
        for(int i=0;i<k;++i) {
            if(z&1) product*=3;
            z=T(z);
        }
        for(int i=0;i<r;++i) scale[i]*=product;
    }
    bool allowed(U x,bool a) const {
        return !(x&1) || (a ? 3*x+1>=Q : 3*x+1<2*Q);
    }
    U pair(U x,bool a) const { return T((T(x)+a*(Q/2))&mask)&mask; }

    // At k=2r the target minus T^k(start) is the sum over i of
    // 4^i * d_i * scale[i], where d_i = 3^q(a-2c)-4w and c,w are
    // the two wrap counts. Its next base-four digit determines a.
    bool prefix(U target) {
        if(start==0 && (target&0xaaaaaaaaaaaaaaaaULL)) return false;
        U x=start, diff=target-ordinary, bits=0;
        for(int i=0;i<r;++i) {
            U a=diff&1;
            if(!allowed(x,a)) return false;
            U raw=T(x)+a*(Q/2), mid=raw&mask, end=T(mid);
            U d=(1+2*(mid&1))*(a-2*(raw>=Q))-4*(end>=Q);
            diff-=d*scale[i];
            if(diff&3) return false;
            diff>>=2;
            x=end&mask;
            bits|=a<<i;
        }
        if(x!=target) return false;
        for(int i=0;i<r;++i) path.push_back(char('0'+((bits>>i)&1)));
        return true;
    }

    bool backward(U y,int depth) {
        ++nodes;
        if(prefix(y)) return true;
        if(!depth) return false;
        for(U m:{2*y,((2*y-1)*inv3)&mask}) {
            if(m>=Q || (T(m)&mask)!=y) continue;
            for(U x:{(2*m)&mask,((2*m-1)*inv3)&mask}) {
                if(!x) continue;
                bool a=((T(x)^m)&(Q/2))!=0;
                if(allowed(x,a) && pair(x,a)==y && backward(x,depth-1)) {
                    path.push_back(a?'1':'0');
                    return true;
                }
            }
        }
        return false;
    }
};

int main(int argc,char **argv) {
    if(argc!=5) return 2;
    int k=std::stoi(argv[1]), depth=std::stoi(argv[4]);
    U x=std::stoull(argv[2]), y=std::stoull(argv[3]);
    if(k<4 || k>60 || k%2 || depth<0 || depth>128 || (x|y)>=(U(1)<<k)) return 2;
    Search s(k,x);
    if(!s.backward(y,depth)) return 1;
    U z=x;
    for(char c:s.path) {
        if(!s.allowed(z,c=='1')) return 3;
        z=s.pair(z,c=='1');
    }
    if(z!=y) return 3;
    std::cout<<k<<" "<<x<<" "<<y<<" "<<s.path<<" "<<s.nodes<<"\n";
}
