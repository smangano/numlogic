// D2.22d review: repeated words. Feed v v v ... through 8 stacked scanners and 9 readers until the joint state at the end
// of a copy repeats. If over that cycle row 8 costs more than EACH of rows 0..7, then for v^k with k large
// P(F^8 x) > max(P(x..F^7 x)), whatever the final fees: the boundary effects are bounded.
// Prints v (as bits, low first) and the 9 x 6 transition counts over the cycle.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <random>
#include <string>
#include <thread>
#include <mutex>
#include <map>
int nx[6],ou[6],dst[6];double pay[6];const int M=8;
struct Res{double g;long c[9][6];int per;};
bool run(const std::vector<char>&v,Res&R,bool cnt){int q[8]={0},a[9]={0},L=v.size();std::map<long,int>seen;std::vector<std::vector<double>>h;double t[9]={0};
 std::vector<std::vector<long>>hc;long cc[54]={0};
 for(int r=0;r<400;r++){long key=0;if(r>=(M+L-1)/L){for(int i=0;i<8;i++)key=key*3+q[i];for(int i=0;i<9;i++)key=key*3+a[i];auto it=seen.find(key);
   if(it!=seen.end()){auto&o=h[it->second];double m=1e18;R.per=r-it->second-0;int s0=it->second;(void)s0;for(int i=0;i<8;i++)m=std::min(m,(t[8]-o[8])-(t[i]-o[i]));R.per=(int)h.size()-it->second;R.g=m/(R.per*L);
     if(cnt)for(int i=0;i<54;i++)R.c[i/6][i%6]=cc[i]-hc[it->second][i];return true;}
   seen[key]=h.size();h.push_back(std::vector<double>(t,t+9));if(cnt)hc.push_back(std::vector<long>(cc,cc+54));}
  for(int j=0;j<L;j++){int b=v[j],J=r*L+j;for(int i=0;i<9;i++){if(J<i)break;int k=2*a[i]+b;t[i]+=pay[k];if(cnt)cc[6*i+k]++;a[i]=dst[k];if(i<8){k=2*q[i]+b;q[i]=nx[k];b=ou[k];}}}}
 return false;}
int main(int c,char**v){int code=atoi(v[1]);int maxL=atoi(v[2]);double secs=atof(v[3]);for(int i=0;i<6;i++){dst[i]=atoi(v[4+i]);pay[i]=atof(v[10+i]);}int z=code;for(int i=0;i<6;i++){nx[i]=(z%6)/2;ou[i]=(z%6)%2;z/=6;}
 std::mutex mu;std::vector<std::pair<double,std::vector<char>>>all;std::vector<std::thread>th;double top=-1e9;std::vector<char>tv;
 for(int t=0;t<4;t++)th.emplace_back([&,t]{std::vector<std::pair<double,std::vector<char>>>loc;double tb=-1e9;std::vector<char>tt;Res R;
  for(int L=1;L<=maxL&&loc.size()<30;L++)for(long x=t;x<(1L<<L);x+=4){std::vector<char>w(L);for(int i=0;i<L;i++)w[i]=x>>i&1;if(run(w,R,0)){if(R.g>tb&&L>1){tb=R.g;tt=w;}if(R.g>1e-9){loc.push_back({R.g,w});if(loc.size()>30)break;}}}
  std::mt19937_64 r(t+3);clock_t e=clock()+(clock_t)(secs*4*CLOCKS_PER_SEC);
  while(clock()<e&&loc.size()<60){int L=5+r()%40;std::vector<char>w(L);for(auto&b:w)b=r()&1;if(!run(w,R,0))continue;double g=R.g;for(int st=0;st<400;){auto y=w;int o=r()%4;size_t a=r()%y.size();if(o<2)y[a]^=1;else if(o==2&&y.size()<60)y.insert(y.begin()+a,r()&1);else if(y.size()>3)y.erase(y.begin()+a);
    if(!run(y,R,0)){st++;continue;}if(R.g>=g){st=R.g>g?0:st+1;g=R.g;w=y;}else st++;if(g>1e-9)break;}if(g>tb){tb=g;tt=w;}if(g>1e-9)loc.push_back({g,w});}
  std::lock_guard<std::mutex>l(mu);all.insert(all.end(),loc.begin(),loc.end());if(tb>top){top=tb;tv=tt;}});
 for(auto&h:th)h.join();printf("best %.6f ",top);for(char b:tv)putchar('0'+b);puts("");std::sort(all.begin(),all.end(),[](auto&a,auto&b){return a.second.size()<b.second.size();});
 for(size_t i=0;i<all.size()&&i<40;i++){Res R;run(all[i].second,R,1);for(char b:all[i].second)putchar('0'+b);printf(" %d",R.per);for(auto&k:R.c)for(long x:k)printf(" %ld",x);puts("");}}
