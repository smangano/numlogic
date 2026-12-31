// D2.22d review: given a reader and charges, look for x with P(F^8 x) > max(P(x),...,P(F^7 x)) on a table.
// Exhaustive for x < 2^lim, then hill climbing on words of up to 120 bits. Prints the best violators.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <random>
#include <thread>
#include <mutex>
typedef unsigned __int128 U;typedef unsigned char B;
B tn[3][256],to[3][256],zn[3],zo[3];B rn[3][256];int rc[3][256];int nx[6],ou[6],dst[6],pay[6],fee[3];
inline int len(U x){unsigned long h=x>>64;return h?128-__builtin_clzl(h):(unsigned long)x?64-__builtin_clzl((unsigned long)x):0;}
inline U tick(U x){int q=0,j=0;U y=0;while(x){int b=x&255;y|=(U)to[q][b]<<j;q=tn[q][b];x>>=8;j+=8;}if(j<120){y|=(U)to[q][0]<<j;}return y>>1;}
inline int price(U x){int a=0,s=0,n=len(x);while(n>=8){int b=x&255;s+=rc[a][b];a=rn[a][b];x>>=8;n-=8;}while(n--){int i=2*a+(int)(x&1);s+=pay[i];a=dst[i];x>>=1;}return s+fee[a];}
int M=8;inline int gap(U x){int m=0;U y=x;for(int i=0;i<M;i++){m=std::max(m,price(y));y=tick(y);}return price(y)-m;}
void put(U x){char s[50];int k=0;if(!x)s[k++]='0';while(x){s[k++]='0'+(int)(x%10);x/=10;}while(k--)putchar(s[k]);}
int main(int c,char**v){int code=atoi(v[1]),lim=atoi(v[2]);double secs=atof(v[3]);for(int i=0;i<6;i++)dst[i]=atoi(v[4+i]);for(int i=0;i<6;i++)pay[i]=atoi(v[10+i]);for(int i=0;i<3;i++)fee[i]=atoi(v[16+i]);if(c>19)M=atoi(v[19]);
 int z=code;for(int i=0;i<6;i++){nx[i]=(z%6)/2;ou[i]=(z%6)%2;z/=6;}
 for(int q=0;q<3;q++)for(int b=0;b<256;b++){int s=q,o=0,a=q,p=0;for(int i=0;i<8;i++){int e=b>>i&1;o|=ou[2*s+e]<<i;s=nx[2*s+e];p+=pay[2*a+e];a=dst[2*a+e];}tn[q][b]=s;to[q][b]=o;rn[q][b]=a;rc[q][b]=p;}
 std::mutex mu;std::vector<std::pair<int,U>>best;int T=4;std::vector<std::thread>th;
 for(int t=0;t<T;t++)th.emplace_back([&,t]{std::vector<std::pair<int,U>>loc;unsigned long S=1ul<<lim;for(unsigned long x=t;x<S;x+=T){int g=gap(x);if(g>0){loc.push_back({g,x});if(loc.size()>200)break;}}
  std::mt19937_64 r(t+7);clock_t e=clock()+(clock_t)(secs*T*CLOCKS_PER_SEC);
  while(clock()<e&&loc.size()<400){int n=12+r()%100;U x=((U)r()<<64|r())&(((U)1<<n)-1);if(r()%2){int p=1+r()%24;U m=x&(((U)1<<p)-1);x=0;for(int i=0;i<n;i+=p)x|=m<<i;}
   int g=gap(x);for(int k=0,st=0;k<20000&&st<1500;k++){U y=x;int o=r()%5,a=r()%(n+1);if(o<2)y^=(U)1<<a;else if(o==2){y^=(U)(r()&15)<<a;}else if(o==3){U lo=((U)1<<a)-1;y=(x&lo)|(x&~lo)<<1|(U)(r()&1)<<a;}else{U lo=((U)1<<a)-1;y=(x&lo)|((x>>1)&~lo);}
    if(len(y)>112)continue;int h=gap(y);if(h>=g){st=h>g?0:st+1;g=h;x=y;}else st++;if(g>0){loc.push_back({g,x});break;}}}
  std::lock_guard<std::mutex>l(mu);best.insert(best.end(),loc.begin(),loc.end());});
 for(auto&h:th)h.join();std::sort(best.begin(),best.end(),[](auto&a,auto&b){return len(a.second)<len(b.second);});for(size_t i=0;i<best.size()&&i<60;i++){printf("%d ",best[i].first);put(best[i].second);puts("");}}
