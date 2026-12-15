// Test the remaining F<=1 starts by reverse reachability within F<=2.
// c++ -std=c++17 -O3 switch_cap.cpp -o /tmp/cap && /tmp/cap 5 36
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U=std::uint64_t;
constexpr U inv3=0xAAAAAAAAAAAAAAABULL;
static_assert(3*inv3==1);
U T(U x) { return (x&1) ? (3*x+1)/2 : x/2; }

struct Graph {
    unsigned k, r, p;
    U Q, mask, words;
    std::vector<bool> seen;
    std::vector<U> next;
    U count[3]{};
    explicit Graph(unsigned k): k(k), r(k/2), p(k%2), Q(U(1)<<k), mask(Q-1),
        words(U(1)<<(k-r)), seen(words*(1+r+r*(r-1)/2)) {}

    bool forced(U x) const {return (x&1) && 3*x+1>=2*Q;}
    U pair(U x,bool a) const {return T((T(x)+a*(Q/2))&mask)&mask;}

    // Store the uncontrolled bits as a binary numeral. Encode the at
    // most two controlled ones by their positions in increasing order.
    // The extra forced flag at odd width is determined by the residue.
    void add(U x) {
        U free=0, code=0, t=x;
        unsigned bits=0, f=p && forced(x);
        for(unsigned j=0;j<k;++j,t=T(t)) {
            if(!(t&1)) continue;
            unsigned i=j/2;
            if(j%2!=p) free|=U(1)<<i;
            else {
                if(++f>2) return;
                if(++bits==1) code=1+i;
                else code=r+i*(i-1)/2+code;
            }
        }
        U id=free+words*code;
        if(!seen[id]) {
            seen[id]=true;
            ++count[f];
            next.push_back(x);
        }
    }

    // Solve the doubled equations mod Q, then replay to check the
    // missing high bit, the control and the guard on every edge.
    void predecessors(U y) {
        for(U mid:{2*y,((2*y-1)*inv3)&mask}) {
            if(mid>=Q || (T(mid)&mask)!=y) continue;
            for(U x:{(2*mid)&mask,((2*mid-1)*inv3)&mask}) {
                bool a=((T(x)^mid)&(Q/2))!=0;
                if((a || !forced(x)) && pair(x,a)==y) add(x);
            }
        }
    }

    // Count every possible parity word having at most 2 selected
    // parities. At odd width compute the forced flag by inverting T.
    void verify() {
        U total[3]{};
        auto record = [&](U x,unsigned s) {
            unsigned f=s+(p && forced(x&mask));
            if(f<=2) ++total[f];
        };
        for(U i=0;i<words;++i) {
            U w=0;
            for(unsigned j=0;j<k-r;++j) w|=((i>>j)&1)<<(2*j+1-p);
            // Insert selected ones. Adding a one at position j changes
            // the inverse weights of later ones, so invert the whole word.
            auto inverse = [](U v) {
                U x=0, scale=1;
                while(v) {
                    scale*=inv3;
                    x-=scale<<__builtin_ctzll(v);
                    v&=v-1;
                }
                return x;
            };
            record(inverse(w),0);
            for(unsigned j=0;j<r;++j) {
                U v=w|(U(1)<<(2*j+p));
                record(inverse(v),1);
                for(unsigned i0=0;i0<j;++i0) record(inverse(v|(U(1)<<(2*i0+p))),2);
            }
        }
        std::cout<<"k="<<k<<" F<=1 reached="<<count[0]+count[1]
                 <<" required="<<total[0]+total[1]<<" F=2 missing="<<total[2]-count[2]<<std::endl;
        if(count[0]!=total[0] || count[1]!=total[1] || count[2]>total[2])
            throw std::runtime_error("coverage failed");
    }

    void run() {
        add(0);
        std::vector<U> current;
        while(!next.empty()) {
            current.clear();
            current.swap(next);
            for(U x:current) predecessors(x);
        }
        verify();
    }
};

int main(int argc,char** argv) {
    int lo=argc>1 ? std::stoi(argv[1]) : 5;
    int hi=argc>2 ? std::stoi(argv[2]) : 36;
    if(lo<5 || hi>40 || hi<lo) return 2;
    for(int k=lo;k<=hi;++k) Graph(k).run();
}
