// Largest width reached on an orbit, by starting width. A price with width <= P <= C*width+c at any stride forces linear growth with slope <= C.
#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <unordered_set>
typedef unsigned __int128 u;int T[6][2];
static int W(u x){uint64_t h=x>>64;return h?128-__builtin_clzll(h):(uint64_t)x?64-__builtin_clzll((uint64_t)x):0;}
static u tick(u x){int q=0,w=W(x)+2;u o=0;for(int i=0;i<w;i++){int e=2*q+(int)((x>>i)&1);if(T[e][1])o|=(u)1<<i;q=T[e][0];}return o>>1;}
int main(){int cs[]={315,5022,13814,13815,13820,14247,17169,28706,28935,40338,40374,40554};
for(int c:cs){int k=c;for(int i=0;i<6;i++){T[i][0]=k%6/2;T[i][1]=k%6%2;k/=6;}printf("%d:",c);
 for(int n=2;n<=18;n+=2){int best=0;long far=0;for(u x=(u)1<<(n-1);x<(u)1<<n;x++){u a=x,b=tick(x);long p=1,l=1,t=0;int m=std::max(W(a),W(b));
  while(a!=b&&t<200000){if(p==l){a=b;p*=2;l=0;}b=tick(b);l++;t++;m=std::max(m,W(b));if(m>120)break;}best=std::max(best,m);far=std::max(far,t);}
  printf(" %d>%d(%ld)",n,best,far);}printf("\n");fflush(stdout);}}
