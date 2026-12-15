// Check every low residue has a legal path to zero, without a 2^k table.
// c++ -O3 -std=c++17 switch_home.cpp -o /tmp/home && /tmp/home 5 39
//
// By SmallMachineHome.all_iff the candidates suffice. Check all of
// those vertices by following the zero-delayed-bit policy to its cycles.
// Each cycle can be exited at any free vertex. First try one alternative
// control followed by the policy. For unresolved cycles, use a finite
// meet-in-the-middle path search. Only successful searches certify a width.
// There is no weight requirement here. "cycles" counts the cycles reached
// from the candidates, "total" includes any additional cycles found by
// exploring exits. Each bridge is printed in forward wire order and checked
// by direct replay. The hash table takes 64 * 2^floor(k/2) bytes, released
// before searching for bridges. Defaults cover the widths 5 through 39.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using U = std::uint64_t;
constexpr U inv3 = 0xAAAAAAAAAAAAAAABULL;
static_assert(3*inv3 == 1);

struct Graph {
    int k;
    U Q, mask;
    U invpow[64];
    explicit Graph(int k): k(k), Q(U(1)<<k), mask(Q-1) {
        U z = -1;
        for(int j=0; j<k; ++j) invpow[j] = z *= inv3;
    }
    // Positions i_j of ones, numbered from j=0 in increasing order.
    // Inverting T by x=2y or x=(2y-1)/3 gives -sum 2^i_j / 3^(j+1).
    U inverse(U word) const {
        U x = 0;
        int j = 0;
        while(word) {
            x += invpow[j++] << __builtin_ctzll(word);
            word &= word-1;
        }
        return x & mask;
    }
    static U T(U x) { return (x&1) ? (3*x+1)>>1 : x>>1; }
    bool forced(U x) const { return (x&1) && 3*x+1 >= 2*Q; }
    U pair(U x, bool a) const {
        return T((T(x)+a*(Q/2))&mask)&mask;
    }
    bool control(U x) const {
        if(forced(x)) return true;
        // Arithmetic in unsigned words suffices: each T loses at most one
        // correct low bit. The wire flips the parity at tick k.
        for(int i=0; i<k; ++i) x=T(x);
        return x&1;
    }

    struct Cycle {
        std::vector<U> vertices;
        std::vector<int> exits;
        bool home = false;
    };
    std::vector<Cycle> cycles;
    // Hash table for the sparse portion actually visited. Encode the
    // residue in the high 48 bits. The low 16 bits are 0 for an empty
    // slot, 1 for the current path, and 2+id for a completed path.
    std::vector<U> label;
    U visited=0;
    U& slot(U x) {
        U i=(x*0x9e3779b97f4a7c15ULL)>>(64-(k/2+3));
        while(label[i] && (label[i]>>16)!=x) i=(i+1)&(label.size()-1);
        return label[i];
    }

    // The only vertices whose decoded id is -1 are on the current path.
    int follow(U x) {
        std::vector<U> path;
        int id;
        while(true) {
            U& entry=slot(x);
            if(entry) {
                id=int(entry&65535)-2;
                if(id<0) {
                    id=int(cycles.size());
                    if(id>65533) throw std::overflow_error("too many cycles");
                    auto i=std::find(path.begin(),path.end(),x);
                    assert(i!=path.end());
                    cycles.push_back({std::vector<U>(i,path.end()),{},false});
                }
                break;
            }
            if(++visited>=label.size()) throw std::overflow_error("hash table full");
            entry=(x<<16)|1;
            path.push_back(x);
            x=pair(x,control(x));
        }
        for(U u:path) slot(u)=(u<<16)|(id+2);
        return id;
    }

    void check_word(U word) {
        U x=inverse(word);
        // Verify the inverse independently by recomputing every parity.
        U bits=0, y=x;
        for(int j=0; j<k; ++j) {
            bits |= (y&1)<<j;
            y=T(y);
        }
        if(bits!=word) throw std::logic_error("parity inversion");
        follow(x);
    }

    U enumerate() {
        // Match SmallMachineHome.Candidate exactly. Put arbitrary bits at
        // 1+k%2, 3+k%2, ...; the two distinguished positions 0 and
        // 2-k%2 (earliest first) take 00, 10, or 11. All others are 0.
        U words=U(1)<<(k/2);
        for(U w=0; w<words; ++w) {
            U m=0;
            for(int i=0; i<k/2; ++i) m |= ((w>>i)&1)<<(2*i+1+(k&1));
            check_word(m);
            check_word(m|1);
            check_word(m|1|(1ULL<<(2-(k&1))));
        }
        return 3*words;
    }

    // Shortcut pairs in both directions. The final edge of every
    // backward branch is checked directly before using it.
    std::unordered_map<U,U> front;
    std::string witness;
    void forward(U x,int n,U word) {
        if(!n) { front.emplace(x,word); return; }
        forward(pair(x,true),n-1,2*word+1);
        if(!forced(x)) forward(pair(x,false),n-1,2*word);
    }
    bool backward(U y,int n) {
        auto it=front.find(y);
        if(it!=front.end()) {
            for(int i=k/2-1; i>=0; --i)
                witness.push_back(((it->second>>i)&1) ? '1' : '0');
            return true;
        }
        if(!n) return false;
        U z=2*y;
        for(U mid:{z,((z-1)*inv3)&mask}) {
            if(mid>=Q || (T(mid)&mask)!=y) continue;
            U d=2*mid;
            for(U x:{d&mask,((d-1)*inv3)&mask}) {
                if(!x && !front.count(0)) continue;
                bool a=((T(x)^mid)&(Q/2))!=0;
                if((a || !forced(x)) && pair(x,a)==y && backward(x,n-1)) {
                    witness.push_back(a ? '1' : '0');
                    return true;
                }
            }
        }
        return false;
    }
    bool bridge(U x,U target=0) {
        int d=k/2;
        front.clear();
        witness.clear();
        forward(x,d,0);
        if(!backward(target,d+10)) return false;
        U y=x;
        for(char c:witness) {
            if(c=='0' && forced(y)) return false;
            y=pair(y,c=='1');
        }
        if(y!=target) return false;
        std::cout<<"k="<<k<<" bridge "<<x<<" -> "<<target<<": "<<witness<<'\n';
        return true;
    }
    bool check() {
        label.resize(U(8)<<(k/2));
        int zero=follow(0);
        cycles[zero].home=true;
        U packed=enumerate();
        int initial=int(cycles.size());
        for(int j=1; j<int(cycles.size()); ++j) {
            // follow may append cycles and move the vector.
            for(int i=0; i<int(cycles[j].vertices.size()); ++i) {
                U x=cycles[j].vertices[i];
                if(forced(x)) continue;
                int to=follow(pair(x,!control(x)));
                cycles[j].exits.push_back(to);
            }
        }
        std::vector<U>().swap(label);
        int bridges=0;
        for(;;) {
            bool changed=false;
            for(auto& c:cycles) {
                if(c.home) continue;
                for(int id:c.exits) if(cycles[id].home) {
                    changed=c.home=true;
                    break;
                }
            }
            if(changed) continue;
            int next=-1;
            for(int j=0; j<initial; ++j)
                if(!cycles[j].home && (next<0 ||
                    cycles[j].vertices.size()<cycles[next].vertices.size())) next=j;
            if(next<0) break;
            if(!bridge(cycles[next].vertices.front())) return false;
            cycles[next].home=true;
            ++bridges;
        }
        std::cout<<"k="<<k<<" packed="<<packed<<" visited="<<visited
            <<" cycles="<<initial<<" total="<<cycles.size()
            <<" bridges="<<bridges <<" PASS"<<std::endl;
        return true;
    }
};

int main(int argc,char** argv) {
    if(argc==5 && std::string(argv[1])=="--path") {
        int k=std::atoi(argv[2]);
        if(k<5 || k>48) return 2;
        Graph g(k);
        U x=std::stoull(argv[3]), target=std::stoull(argv[4]);
        if(x>=g.Q || target>=g.Q) return 2;
        return g.bridge(x,target) ? 0 : 1;
    }
    int lo=argc>1 ? std::atoi(argv[1]) : 5;
    int hi=argc>2 ? std::atoi(argv[2]) : 39;
    if(lo<5 || hi>48 || hi<lo) return 2;
    for(int k=lo; k<=hi; ++k) if(!Graph(k).check()) {
        std::cerr<<"k="<<k<<" unresolved\n";
        return 1;
    }
}
