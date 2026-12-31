// For every three-state table (code in base 6, start state 0): does some small start grow with a
// repeating top?  Test: top D bits equal at ticks t, t-p, t-2p with the same positive gain each time.
// Reported separately for bit-keeping tables (each reachable state writes different bits on 0 and 1).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
#include <cstring>
using namespace std; typedef vector<uint8_t> R;
int nx[3][2],ou[3][2]; bool quiet[3];
bool step(const R&x,R&y){ // returns false when the flush never ends
  y.clear(); int q=0; size_t i=0,n=x.size(); int extra=0;
  while(i<n||!quiet[q]){ int b=i<n?x[i]:0; int o=ou[q][b]; q=nx[q][b]; if(i>0)y.push_back(o); i++; if(i>n&&++extra>8)return false; }
  while(!y.empty()&&!y.back())y.pop_back(); return true; }
int main(int c,char**v){ int D=atoi(v[1]),T=atoi(v[2]),SE=atoi(v[3]),P=atoi(v[4]); int lo=atoi(v[5]),hi=atoi(v[6]);
  long cnt[2][4]={}; 
  for(int code=lo;code<hi;code++){ int k=code; for(int q=0;q<3;q++)for(int b=0;b<2;b++){int z=k%6;k/=6;nx[q][b]=z/2;ou[q][b]=z&1;}
    for(int q=0;q<3;q++){int t=q;bool ok=true;for(int i=0;i<6;i++){ok&=ou[t][0]==0;t=nx[t][0];}quiet[q]=ok;}
    bool re[3]={true,false,false}; for(int i=0;i<3;i++)for(int q=0;q<3;q++)if(re[q])for(int b=0;b<2;b++)re[nx[q][b]]=true;
    bool keep=true; for(int q=0;q<3;q++)if(re[q]&&ou[q][0]==ou[q][1])keep=false;
    bool elig=true,grow=false,reg=false; int rs=0,rp=0;
    for(int s=1;s<=SE&&elig&&!reg;s++){ vector<R> h; R x; for(int z=s;z;z>>=1)x.push_back(z&1); h.push_back(x);
      bool dead=false; for(int t=0;t<T;t++){ R y; if(!step(h.back(),y)){elig=false;break;} if(y.empty()||y.size()>6000){dead=true; if(y.size()>6000){h.push_back(y);dead=false;} break;} h.push_back(y);} 
      if(!elig||dead)continue; const R&a=h.back(); if((int)a.size()<3*D)continue; grow=true; int L=h.size()-1;
      for(int p=1;p<=P&&2*p<=L;p++){ const R&b=h[L-p],&d=h[L-2*p]; if(b.size()>=a.size()||a.size()-b.size()!=b.size()-d.size()||(int)d.size()<D)continue; bool eq=true;
        for(int i=1;i<=D&&eq;i++)eq=a[a.size()-i]==b[b.size()-i]&&b[b.size()-i]==d[d.size()-i]; if(eq){reg=true;rs=s;rp=p;break;} } }
    if(!elig)continue; cnt[keep][0]++; cnt[keep][1]+=grow; cnt[keep][2]+=reg; if(keep&&reg)printf("BITKEEPING REGULAR code=%d seed=%d p=%d\n",code,rs,rp); }
  for(int k=0;k<2;k++)printf("%s: eligible %ld, some start grows %ld, with a repeating top %ld\n",k?"bit-keeping":"bit-losing",cnt[k][0],cnt[k][1],cnt[k][2]); }
