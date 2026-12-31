// Review of D2.22c: the block rule alone (plain k-induction, no learner), depth m:
//   for all n >= m: x_0..x_{m-1} < 2^n  =>  x_m < 2^n.
// Column method: a list of m scanner states; row i+1 reads what row i emits, each row's
// first emission is dropped. After n low digits of an x < 2^n the remaining output of the
// first i rows, reading zeros, is floor(x_i / 2^(n-i)); so x_i < 2^n iff it is < 2^i.
// All lists reachable from the 2^m starts are enumerated, which covers every n >= m.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
typedef uint64_t u;typedef unsigned __int128 U;
int nx[3][2],ou[3][2];
struct Set{std::vector<u>t;u n=0,m;Set(u k):t(k,~0ull),m(k-1){}bool add(u x){u h=(x*0x9E3779B97F4A7C15ull);h^=h>>29;h&=m;while(t[h]!=~0ull){if(t[h]==x)return false;h=(h+1)&m;}t[h]=x;n++;return true;}};
u feed(u w,int k,int&b){u r=0;for(int i=0;i<k;i++){int q=w>>2*i&3;r|=(u)nx[q][b]<<2*i;b=ou[q][b];}return r;}
// first row index i (1..m) whose remaining output is >= 2^i, or 0
int bad(u w,int m){int s[33];for(int i=0;i<m;i++)s[i]=w>>2*i&3;
 // read zeros; digits of row i at position >= i must vanish. 3m+8 columns suffice to go quiet or fail.
 int first=0;for(int c=0;c<3*m+8;c++){int b=0,lim=first?first-1:m;for(int i=0;i<lim;i++){int q=s[i];int o=ou[q][b];s[i]=nx[q][b];b=o;if(b&&c>=i+1){first=i+1;break;}}}
 return first;}
int main(int c,char**v){int code=atoi(v[1]),lo=atoi(v[2]),hi=atoi(v[3]);u cap=1ull<<atoi(v[4]);int z=code;for(int i=0;i<6;i++){nx[i/2][i%2]=(z%6)/2;ou[i/2][i%2]=(z%6)%2;z/=6;}
 for(int m=lo;m<=hi;m++){Set S(cap);std::vector<u>q;std::vector<uint32_t>par;std::vector<u>low;u hit=0;
  {std::vector<u>cur{0},cx{0};for(int k=0;k<m;k++){std::vector<u>nw,nz;Set T(1ull<<(k<4?6:(k+3<27?k+3:27)));for(u j=0;j<cur.size();j++)for(int b0=0;b0<2;b0++){int b=b0;u r=feed(cur[j],k,b);r|=(u)nx[0][b]<<2*k;if(T.add(r)){nw.push_back(r);nz.push_back(cx[j]|(u)b0<<k);}}cur.swap(nw);cx.swap(nz);}
   for(u j=0;j<cur.size();j++)if(S.add(cur[j])){q.push_back(cur[j]);low.push_back(cx[j]);}}
  u starts=q.size();bool fail=false,over=false;for(u i=0;i<q.size();i++){if(bad(q[i],m)==m){fail=true;hit=i;break;}for(int b0=0;b0<2;b0++){int b=b0;u r=feed(q[i],m,b);if(S.add(r)){q.push_back(r);par.push_back((uint32_t)(i<<1|b0));}}if(S.n>cap*7/10){over=true;break;}}
  printf("%5d depth %2d: %s, lists %lu (starts %lu)\n",code,m,fail?"refuted":over?"over the limit":"HOLDS",(u)q.size(),starts);if(fail&&m==hi){printf("witness %d %d %lu ",code,m,0ul);std::vector<int>bs;u i=hit;while(i>=starts){uint32_t e=par[i-starts];bs.push_back(e&1);i=e>>1;}printf("low=%lu high=",low[i]);for(int k=bs.size();k--;)putchar('0'+bs[k]);printf("\n");}fflush(stdout);if(!fail)break;}}
