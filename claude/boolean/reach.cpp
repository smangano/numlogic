// Symbolic reasoning over all inputs of one width.
//
// S_t = set of values held by the wires at tick t over all live inputs of
// width at most B (1 <= x < 2^B). A symbolic method stores S_t as a Boolean
// formula. We measure the smallest levelled decision diagram for S_t (the
// minimal deterministic automaton reading the wires in a fixed order, which
// is the reduced ordered BDD without skipped levels), reading low wire first
// and reading high wire first, and compare it with |S_t| and with a random
// set of the same size and width.
//
// Build: g++ -O2 -std=c++17 -o reach reach.cpp     Run: ./reach B [tickStep] [lastTick]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <unordered_map>
#include <random>
using namespace std;
typedef unsigned __int128 u128;
typedef uint64_t u64;

static int W;                       // number of wires used at this tick
static vector<unordered_map<u64,uint32_t>> table;   // one table per level
static vector<uint32_t> nextId;

// vals sorted so that the wire read first is the most significant sort key.
// bit(d,v) is the wire read at depth d.
template<class BitFn>
static uint32_t build(const vector<u64>& vals, size_t lo, size_t hi, int d, BitFn bit){
  if(lo==hi) return 0;              // empty
  if(d==W) return 1;                // accepted word
  size_t mid = lo;
  { // first index whose wire d is 1 (range is sorted on that key)
    size_t a=lo, b=hi;
    while(a<b){ size_t m=(a+b)/2; if(bit(d,vals[m])) b=m; else a=m+1; }
    mid=a;
  }
  uint32_t l = build(vals, lo, mid, d+1, bit);
  uint32_t r = build(vals, mid, hi, d+1, bit);
  u64 key = ((u64)l<<32) | r;
  auto &tab = table[d];
  auto it = tab.find(key);
  if(it!=tab.end()) return it->second;
  uint32_t id = nextId[d]++;
  tab.emplace(key,id);
  return id;
}

static u64 rev(u64 v){ u64 r=0; for(int i=0;i<W;i++) if(v>>i&1) r |= (u64)1<<(W-1-i); return r; }

static u64 diagram(vector<u64> vals, bool lowFirst){
  table.assign(W, {}); nextId.assign(W, 2);
  if(lowFirst){
    for(auto &v: vals) v = rev(v);
    sort(vals.begin(), vals.end());
    // after reversal the wire read at depth d is bit W-1-d of the stored key
  } else sort(vals.begin(), vals.end());
  auto bit = [](int d, u64 v){ return (v>>(W-1-d))&1; };
  build(vals, 0, vals.size(), 0, bit);
  u64 n=0; for(int d=0;d<W;d++) n += table[d].size();
  return n;
}

int main(int argc,char**argv){
  int B = argc>1 ? atoi(argv[1]) : 16;
  int stepT = argc>2 ? atoi(argv[2]) : 1;
  int lastT = argc>3 ? atoi(argv[3]) : 1<<30;     // stop after this tick
  vector<u64> cur; cur.reserve((size_t)1<<B);
  for(u64 x=1; x<((u64)1<<B); x++) cur.push_back(x);
  mt19937_64 rng(12345);
  printf("# B=%d\n# tick states wires lowFirst highFirst random lowFirst/states\n", B);
  u64 peakLow=0, peakHigh=0, peakStates=0; int peakTick=0;
  for(int t=0;;t++){
    sort(cur.begin(), cur.end());
    cur.erase(unique(cur.begin(), cur.end()), cur.end());
    u64 mx = cur.back(); W=0; while(mx>>W) W++;
    if(t%stepT==0 || cur.size()<=2){
      u64 lowF = diagram(cur, true), highF = diagram(cur, false);
      // control: random set, same size, same number of wires
      vector<u64> rnd; rnd.reserve(cur.size());
      u64 mask = (W>=64)? ~0ULL : (((u64)1<<W)-1);
      while(rnd.size()<cur.size()){ rnd.push_back(rng()&mask); }
      sort(rnd.begin(), rnd.end()); rnd.erase(unique(rnd.begin(), rnd.end()), rnd.end());
      u64 rndF = diagram(rnd, true);
      printf("%d %zu %d %llu %llu %llu %.3f\n", t, cur.size(), W,
        (unsigned long long)lowF, (unsigned long long)highF, (unsigned long long)rndF,
        (double)lowF/cur.size());
      fflush(stdout);
      if(lowF>peakLow){ peakLow=lowF; peakHigh=highF; peakStates=cur.size(); peakTick=t; }
    }
    if(cur.size()<=2 || t>=lastT) break;
    for(auto &v: cur){
      u128 z = v;
      z = (z&1) ? (3*z+1)/2 : z/2;
      if(z>>63){ fprintf(stderr,"overflow\n"); return 1; }
      v = (u64)z;
    }
  }
  printf("# peak lowFirst: tick %d states %llu lowFirst %llu highFirst %llu\n",
    peakTick, (unsigned long long)peakStates, (unsigned long long)peakLow, (unsigned long long)peakHigh);
  return 0;
}
