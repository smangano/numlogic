// how deep does one tick reach in a fair random past word?  tick on 1r = Q(r), on 0r = P(P(r)); R on 0 passes three P
#include <cstdio>
#include <cstdint>
#include <vector>
#include <cstdlib>
using namespace std;
static uint64_t s=88172645463325252ULL; static uint64_t rn(){s^=s<<13;s^=s>>7;s^=s<<17;return s*2685821657736338717ULL;}
int main(int c,char**v){ int part=atoi(v[1]); s+=part*7919ULL; const int D=1<<14; long M=atol(v[2]); long hist[16]={0}; double deg[16]={0};
 for(long m=0;m<M;m++){ vector<char> w; if(rn()>>63)w={1}; else w={0,0}; int d=0; int lev=0; // word of states 0=P 1=Q 2=R
  while(!w.empty()&&d<D&&w.size()<200000){ int b=rn()>>63; vector<char> n; for(char q:w){ if(q==0)n.push_back(b?1:0); else if(q==1){ if(!b)n.push_back(2); b^=1; } else { if(!b){n.push_back(0);n.push_back(0);n.push_back(0);} else n.push_back(1); b^=1; } } w.swap(n); d++; if((d&(d-1))==0){lev=__builtin_ctz(d); if(!w.empty()){hist[lev]++; for(char q:w)deg[lev]+=q==2?2:1;}} } }
 for(int l=0;l<=14;l++)printf("%d %ld %.0f\n",1<<l,hist[l],deg[l]); }
