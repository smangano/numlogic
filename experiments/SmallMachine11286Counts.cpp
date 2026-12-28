// c++ -O3 -std=c++17 experiments/SmallMachine11286Counts.cpp -o /tmp/counts
// /tmp/counts [states=5] [most-significant-first=0] [seed=11]
//
// A reader records its final state and the exact number of traversals
// of every (state,letter) edge. Test all rooted binary transition tables
// up to renaming, with arbitrary acceptance on those statistics.
//
// At a fixed cutoff, close F(seed) under both F and *arbitrary* changes
// of input preserving the statistics. Reaching seed is a finite proof of
// impossibility. Failure to reach seed is inconclusive.
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
using namespace std;
constexpr int maxBits=14, maxStates=7, N=1<<maxBits, bins=4*N;
int states,seed;
bool msb;
array<int,2*maxStates> g;
array<unsigned,N> tick,widths;
array<int,N> linkNext,rep;
array<uint64_t,N> key;
array<int,bins> top;
array<unsigned,bins> tag;
unsigned epoch;
uint64_t tables,failed;
array<uint64_t,maxBits+1> at;

unsigned step(unsigned x) {
    unsigned q=0,y=0;
    for(int i=0;x||q;++i,x>>=1){
        unsigned row=11286;
        for (unsigned j=0;j<2*q+(x&1);++j) row/=6;
        q=row%6/2;
        y|=(row&1)<<i;
    }
    return y>>1;
}

// The four-bit count slots cannot overflow at these widths.
// Use the high four bits for the final reader state.
uint64_t signature(unsigned x){
    unsigned q=0;
    uint64_t value=0;
    for(unsigned i=0;i<widths[x];++i){
        unsigned e=2*q+((x>>(msb?widths[x]-1-i:i))&1);
        value+=uint64_t(1)<<(4*e);
        q=g[e];
    }
    return value|(uint64_t(q)<<60);
}

bool hits(unsigned n){
    // Hash collisions are resolved by comparing complete signatures.
    ++epoch;
    assert(epoch);
    for(unsigned x=1;x<n;++x) {
        uint64_t k=key[x];
        unsigned h=(k*0x9e3779b97f4a7c15ULL)>>(64-maxBits-2);
        while(tag[h]==epoch && key[top[h]]!=k) h=(h+1)%bins;
        linkNext[x]=tag[h]==epoch?top[h]:0;
        top[h]=x; tag[h]=epoch; rep[x]=h;
    }
    static unsigned todo[N+1];
    unsigned end=0;
    todo[end++]=tick[seed];
    for(unsigned i=0;i<end;i++){
        unsigned h=rep[todo[i]];
        for(int x=top[h];x;x=linkNext[x]){
            if(unsigned(x)==unsigned(seed))return true;
            if(tick[x]<n)todo[end++]=tick[x];
        }
        top[h]=0;
    }
    return false;
}
void test(){
    ++tables;
    unsigned first=1;
    for(int b=1;b<=maxBits;b++){
        unsigned n=1u<<b;
        if(n<=tick[seed]||n<=unsigned(seed))continue;
        for(unsigned i=first;i<n;++i) key[i]=signature(i);
        first=n;
        if(hits(n)){++at[b];return;}
    }
    if(++failed<=4){
        cout<<"Unresolved: ";
        for(int i=0;i<2*states;i++) cout<<g[i];
        cout<<'\n';
    }
}
void enumerate(int i,int known){
    if(i==2*known){
        if(known==states)test();
        return;
    }
    // Label states in order of discovery. The next destination can
    // be a previously seen state or the first unused label.
    for(int q=0;q<=known && q<states;++q){
        g[i]=q;
        enumerate(i+1,known+(q==known));
    }
}
int main(int argc,char**argv){
    int count=argc<2?5:atoi(argv[1]);
    msb=argc>=3&&atoi(argv[2]);
    seed=argc<4?11:atoi(argv[3]);
    if(count<1||count>maxStates||seed<1||seed>=N||step(seed)>=N)return 2;
    for(int x=1;x<N;x++){
        tick[x]=step(x);
        widths[x]=widths[x/2]+1;
        assert(tick[x]>0);
    }
    // Controls. On the expanding map x -> 2x, the number of digits
    // already separates 1 from 2. On the actual eight-cycle through 138
    // closure alone forces return. Test both even with one reader state.
    int original=seed;
    for (unsigned x=1;x<512;++x) key[x]=signature(x);
    seed=1;
    for (unsigned x=1;x<512;++x) tick[x]=2*x;
    assert(!hits(512));
    for (unsigned x=1;x<512;++x) tick[x]=step(x);
    seed=138;
    assert(hits(512));
    seed=original;
    cout<<"11286 "<<seed<<" -> "<<tick[seed]<<" "<<(msb?"MSB":"LSB")<<" first"<<endl;
    for(states=1;states<=count;states++){
        tables=failed=0;
        at.fill(0);
        enumerate(0,1);
        cout<<states<<" states, "<<tables<<" tables, "<<failed<<" unresolved. By least width:";
        for(int b=1;b<=maxBits;b++)if(at[b])cout<<" "<<b<<"="<<at[b];
        cout<<endl;
    }
}
