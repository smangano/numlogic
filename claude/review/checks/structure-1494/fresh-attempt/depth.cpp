// for the bit-keeping tables with a repeating top: least repeat time p as a function of the depth D compared
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std; typedef vector<uint8_t> R; int nx[3][2],ou[3][2]; bool quiet[3];
static void step(const R&x,R&y){ y.clear(); int q=0; size_t i=0,n=x.size(); while(i<n||!quiet[q]){ int b=i<n?x[i]:0; int o=ou[q][b]; q=nx[q][b]; if(i>0)y.push_back(o); i++; if(i>n+8)break; } while(!y.empty()&&!y.back())y.pop_back(); }
int main(int c,char**v){ for(int a=1;a+1<c;a+=2){ int code=atoi(v[a]),s=atoi(v[a+1]),k=code; for(int q=0;q<3;q++)for(int b=0;b<2;b++){int z=k%6;k/=6;nx[q][b]=z/2;ou[q][b]=z&1;}
  for(int q=0;q<3;q++){int t=q;bool ok=true;for(int i=0;i<6;i++){ok&=ou[t][0]==0;t=nx[t][0];}quiet[q]=ok;}
  int T=2400; vector<R> h(T+1); for(int z=s;z;z>>=1)h[0].push_back(z&1); for(int t=0;t<T;t++)step(h[t],h[t+1]);
  printf("code %d seed %d: width at tick %d = %zu; least repeat time by depth:",code,s,T,h[T].size());
  for(int D: {15,30,60,120,240,480}){ int best=-1; for(int p=1;p<=1000&&best<0;p++){ const R&A=h[T],&B=h[T-p]; if((int)B.size()<D)break; bool eq=true; for(int i=1;i<=D&&eq;i++)eq=A[A.size()-i]==B[B.size()-i]; if(eq)best=p; } printf(" %d:%d",D,best);} puts(""); } }
