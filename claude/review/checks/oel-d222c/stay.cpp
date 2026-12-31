// Review of D2.22c. For capacity n: over ALL x < 2^n, the longest run of ticks
// x_0..x_{s-1} < 2^n that is followed by x_s >= 2^n. Such an input refutes the block
// rule ("m consecutive values fit => the next fits") for every m <= s, m <= n.
// Exhaustive in x for each n. Orbits that never leave the range are skipped.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
typedef uint64_t u;
int nx[6],out[6];
u tick(u x){int q=0;u y=0;int j=0;while(x>>j||q!=0||j==0){int i=2*q+((x>>j)&1);if(out[i])y|=(u)1<<j;q=nx[i];j++;
  if(j>60)break; if(!(x>>j)){ // two flush zeros, as in the lab
    for(int f=0;f<2;f++){int k=2*q;if(out[k])y|=(u)1<<j;q=nx[k];j++;}break;}}
  return y>>1;}
int main(int c,char**v){int N=atoi(v[1]);for(int a=2;a<c;a++){int code=atoi(v[a]),z=code;for(int i=0;i<6;i++){nx[i]=(z%6)/2;out[i]=(z%6)%2;z/=6;}
 printf("%5d first ticks of 1..6:",code);for(u x=1;x<7;x++)printf(" %lu",tick(x));printf("\n      n:stay(input)");
 int best=0;for(int n=4;n<=N;n++){u S=(u)1<<n;std::vector<int>d(S,0);// 0 new,-1 stays forever,>0 stay
  std::vector<u>p;int m=0;u w=0;for(u x=0;x<S;x++){if(d[x])continue;p.clear();u y=x;while(y<S&&!d[y]){d[y]=-2;p.push_back(y);y=tick(y);}
   int e=y>=S?0:(d[y]>0?d[y]:-1);for(int i=p.size()-1;i>=0;i--){d[p[i]]=e<0?-1:++e;if(d[p[i]]>m){m=d[p[i]];w=p[i];}}}
  printf(" %d:%d(%lu)",n,m,w);if((m<n?m:n)>best)best=m<n?m:n;fflush(stdout);}
 printf("\n      block rule refuted for every depth 1..%d\n",best);}}
