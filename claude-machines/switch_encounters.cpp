// c++ -std=c++17 -O3 switch_encounters.cpp -o /tmp/encounters
// /tmp/encounters 5 54
// /tmp/encounters 5 54 --words 10
// /tmp/encounters 5 53 --passing 6
// /tmp/encounters 55 60 --probe AAAAAAB
//
// An encounter has F=1 with its only one at index 1 (indices start at 0).
// Let L=ceil(k/2). The greedy policy chooses delayed zero whenever free.
// If the greedy successor y is free, or forced with P_k(y)=1, F reaches
// zero within two greedy pairs. Otherwise this encounter survives.
//
// At each survivor, A takes L greedy pairs. B changes just the first
// wire, then takes L-2 greedy pairs. Each move ends at a new encounter.
// See the accompanying argument for these shift facts. We check whether
// switching strategy at a cycle immediately gives a failing encounter.
// We also compute the least number of moves to a failing encounter when
// either move may be selected afresh. A failing encounter has depth zero.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
constexpr U inv3 = 0xAAAAAAAAAAAAAAABULL;
static_assert(3*inv3 == 1);

static U T(U x) { return (x&1) ? (3*x+1)>>1 : x>>1; }

struct Shortcuts {
    static constexpr int chunk = 12;
    // T^chunk(2^chunk h + t) = slope[t]*h + base[t].
    U base[1<<chunk], slope[1<<chunk];
    Shortcuts() {
        for (int i=0; i<(1<<chunk); ++i) {
            U x=i, a=1;
            for (int j=0; j<chunk; ++j) {
                if (x&1) a*=3;
                x=T(x);
            }
            base[i]=x;
            slope[i]=a;
        }
    }
};
const Shortcuts table;

// In word mode the root is 1. Appending A or B adds binary digit 0 or 1.
// Count the starts passing the initial test and all later tests along
// this word, including the one at the resulting encounter.
struct Word {
    U count=0, start=0;
    int width=0;
};
static std::vector<Word> words;
static bool list_passing=false;
static std::string probe;
static std::string spelling(unsigned index) {
    std::string s;
    while (index>1) { s+=(index%2 ? 'B':'A'); index/=2; }
    std::reverse(s.begin(),s.end());
    return s.empty() ? "-" : s;
}

struct Graph {
    int k, length;
    U Q, mask, invpow[64];
    U survivors=0, cycles[2]={};
    static constexpr int limit=8;
    std::array<U,limit+1> counts{}, witness{};

    explicit Graph(int width): k(width), length((k+1)/2), Q(U(1)<<k), mask(Q-1) {
        U z=-1;
        for (int j=0; j<k; ++j) invpow[j]=z*=inv3;
    }
    bool forced(U x) const { return (x&1) && 3*x+1 >= 2*Q; }
    U pair(U x,int a) const { return T((T(x)+a*(Q/2))&mask)&mask; }
    int wire(U x) const {
        // P_k(x). Unsigned overflow preserves all needed low bits.
        // Each remaining shortcut step loses at most one bit.
        int i=k;
        constexpr int d=Shortcuts::chunk;
        for (; i>=d; i-=d) {
            U t=x&((1<<d)-1);
            x=(x>>d)*table.slope[t]+table.base[t];
        }
        while (i--) x=T(x);
        return x&1;
    }
    bool survives(U x) const {
        // In all calls x is an encounter or an enumerated candidate
        // that still needs its first guard checked (odd k).
        if (forced(x)) return false;
        if (!forced(pair(x,0)) && !forced(pair(x,1))) return false;
        U y=pair(x,wire(x));
        return forced(y) && !wire(y);
    }
    U move(U x,int alternate) const {
        // Called only at surviving encounters. On move A, only the
        // second wire is forced. On B every wire is free.
        x=pair(x,wire(x)^alternate);
        for (int i=1; i<length-alternate; ++i)
            x=pair(x,(i==1 && !alternate) ? 1 : wire(x));
        return x;
    }
    // Floyd's algorithm with one step of the slower path every
    // second iteration. A survivor on a cycle meets itself.
    bool cyclic(U x,int alternate) const {
        U slow=x, fast=x;
        bool advance=false;
        do {
            fast=move(fast,alternate);
            if (advance) slow=move(slow,alternate);
            advance=!advance;
            if (!advance && slow==fast) return slow==x;
        } while (survives(fast));
        return false;
    }
    int depth(U x,int cap) const {
        // Minimum number of encounter moves to failure, truncated at cap.
        if (!cap || !survives(x)) return 0;
        int a=depth(move(x,0),cap-1);
        return 1+(a ? depth(move(x,1),a) : 0);
    }
    void visit(U x, unsigned index, U start) const {
        Word& w=words[index];
        ++w.count;
        if (!w.width) { w.width=k; w.start=start; }
        if (2*index >= words.size()) {
            if (list_passing)
                std::cout<<k<<" "<<start<<" "<<spelling(index)<<" "<<x<<"\n";
            return;
        }
        for (int alt=0; alt<2; ++alt) {
            U y=move(x,alt);
            if (survives(y)) visit(y,2*index+alt,start);
        }
    }
    void check(U x) {
        x&=mask;
        if (!survives(x)) return;
        if (!probe.empty()) {
            U y=x;
            for (char letter:probe) {
                y=move(y,letter=='B');
                if (!survives(y)) return;
            }
            std::cout<<"Survives "<<probe<<" width="<<k<<" start="<<x<<" end="<<y<<std::endl;
            std::exit(0);
        }
        if (!words.empty()) { visit(x,1,x); return; }
        ++survivors;
        int d=depth(x,limit);
        if (d==limit) throw std::runtime_error("increase the depth limit");
        ++counts[d];
        witness[d]=x;
        for (int alt=0; alt<2; ++alt) {
            U y=move(x,alt);
            if (!survives(y) || !cyclic(x,alt)) continue;
            ++cycles[alt];
            U exit=move(x,1-alt);
            std::cout<<"k="<<k<<" cycle vertex "<<(alt?'B':'A')<<" "<<x
                     <<" next="<<y<<" exit="<<exit<<std::endl;
            if (survives(exit)) throw std::runtime_error("immediate escape failed");
        }
    }
    // Build x = -sum 2^(position_j)/3^(j+1) mod Q from the positions
    // of ones in its parity word, sorted increasingly from j=0.
    void enumerate(U x,int j,int t) {
        if (t>=k) { check(x); return; }
        enumerate(x,j,t+2);
        enumerate(x+(invpow[j]<<t),j+1,t+2);
    }
    void run() {
        // Survival requires P_1=P_2=1 (an odd middle, then a forced start).
        // At even widths P_0=0, P_2=1, all higher even positions 0.
        // At odd widths P_1=1, all higher odd positions 0, and G=0.
        // P_0 can be either value. Bits here are in temporal order.
        if (k&1) {
            enumerate((invpow[0]<<1)+(invpow[1]<<2),2,4);            // 011
            enumerate(invpow[0]+(invpow[1]<<1)+(invpow[2]<<2),3,4); // 111
        } else {
            enumerate((invpow[0]<<1)+(invpow[1]<<2),2,3);            // 011
        }
        if (!probe.empty()) {
            std::cout<<"No survivors of "<<probe<<" at width "<<k<<std::endl;
            return;
        }
        if (!words.empty()) return;
        std::cout<<"k="<<k<<" survivors="<<survivors
                 <<" cyclic_A="<<cycles[0]<<" cyclic_B="<<cycles[1];
        for (int i=1; i<limit; ++i) if (counts[i]) {
            std::cout<<" depth"<<i<<"="<<counts[i];
            if (i>=3) std::cout<<" witness="<<witness[i];
        }
        std::cout<<std::endl;
    }
};

int main(int argc,char** argv) {
    int lo=argc>1 ? std::atoi(argv[1]) : 5;
    int hi=argc>2 ? std::atoi(argv[2]) : 52;
    if (lo<5 || hi>60 || hi<lo) return 2;
    if (argc==5 && std::string(argv[3])=="--probe") {
        probe=argv[4];
        if (probe.empty() || probe.find_first_not_of("AB")!=std::string::npos) return 2;
    } else if (argc>3) {
        list_passing = std::string(argv[3])=="--passing";
        if (argc!=5 || (!list_passing && std::string(argv[3])!="--words")) return 2;
        int depth=std::atoi(argv[4]);
        if (depth<1 || depth>18) return 2;
        words.resize(1u<<(depth+1));
    }
    for (int k=lo; k<=hi; ++k) Graph(k).run();
    if (list_passing) return 0;
    for (unsigned j=1; j<words.size(); ++j) {
        const auto& w=words[j];
        std::cout<<spelling(j)<<" "<<w.count<<" "<<w.width<<" "<<w.start<<"\n";
    }
}
