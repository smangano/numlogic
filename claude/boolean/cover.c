// Width-drop step of the induction on width, by residue classes.
//
// Task at width B: every x with top lit wire B-1 (2^(B-1) <= x < 2^B) must
// reach a value below 2^(B-1).
//
// A class certificate fixes the low j wires (j <= B-1). All members then share
// their first j low-wire readings, and after j ticks hold  a + 3^s * y  where
// y is the unread part. The class is closed at depth j when the largest
// member is already below 2^(B-1):   a + 3^s * (2^(B-j) - 1) < 2^(B-1).
// Classes that are still open at depth B-1 contain one input each; those
// inputs are followed individually ("singles").
//
// Output per width: inputs, closed classes, singles, total certificates,
// the growth exponent, the worst drop tick and width among singles, and how
// many inputs are still at or above 2^(B-1) after 2B and 3B ticks.
//
// Build: gcc -O2 -o cover cover.c -lm     Run: ./cover 28
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
static int B;
static uint64_t closedClasses, singles, late2, late3;
static int worstTick, worstWidth;
static u128 pow3[80];

static int bitlen(u128 v){ int n=0; while(v){ n++; v>>=1; } return n; }

static void follow(uint64_t x){            // one input, followed tick by tick
  u128 v=x; u128 floor=(u128)1<<(B-1); int t=0, w=B;
  while(v>=floor){
    v = (v&1) ? (3*v+1)/2 : v/2; t++;
    int l=bitlen(v); if(l>w) w=l;
    if(t==2*B && v>=floor) late2++;
    if(t==3*B && v>=floor) late3++;
  }
  if(t>worstTick) worstTick=t;
  if(w>worstWidth) worstWidth=w;
}

// node: the low j wires are r; after j ticks the state is (a,s)
static void dfs(int j, uint64_t r, u128 a, int s){
  // members: r + 2^j*y with y in [2^(B-1-j), 2^(B-j))
  u128 top = a + pow3[s]*((((u128)1)<<(B-j))-1);
  if(top < ((u128)1<<(B-1))){ closedClasses++; return; }
  if(j==B-1){ singles++; follow(r + ((uint64_t)1<<(B-1))); return; }
  for(int b=0;b<2;b++){
    u128 v = a + pow3[s]*b;                // value seen when wire j is b
    if((v&1)==0) dfs(j+1, r + ((uint64_t)b<<j), v/2, s);
    else         dfs(j+1, r + ((uint64_t)b<<j), (3*v+1)/2, s+1);
  }
}

int main(int argc,char**argv){
  int maxB = argc>1 ? atoi(argv[1]) : 24;
  pow3[0]=1; for(int i=1;i<80;i++) pow3[i]=pow3[i-1]*3;
  printf("# B inputs closed singles certificates log2(cert)/B step worstTick worstWidth after2B after3B\n");
  double prev=0;
  for(B=4;B<=maxB;B++){
    closedClasses=singles=late2=late3=0; worstTick=0; worstWidth=0;
    dfs(0,0,0,0);
    uint64_t cert=closedClasses+singles;
    double lg=log2((double)cert);
    printf("%d %llu %llu %llu %llu %.4f %.4f %d %d %llu %llu\n", B,
      (unsigned long long)1<<(B-1), (unsigned long long)closedClasses,
      (unsigned long long)singles, (unsigned long long)cert, lg/B, lg-prev,
      worstTick, worstWidth, (unsigned long long)late2, (unsigned long long)late3);
    fflush(stdout);
    prev=lg;
  }
  return 0;
}
