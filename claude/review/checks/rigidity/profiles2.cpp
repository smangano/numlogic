// Like profiles.cpp, but counts residuals in both reading directions at every cut n of R_N:
// low to high = distinct sets {H : L + 2^n H in R_N} over all L (including empty); high to low = distinct sets {L : ...} over all H < 2^(w-n) (including empty).
#include <bits/stdc++.h>
using namespace std; typedef uint64_t L;
static int E[3][2];
static inline L F(L x){ L out=0; int q=0,i=0; while(x||q){ int b=x&1; x>>=1; int e=E[q][b]; out|=(L)(e&1)<<i; i++; q=e>>1; } return out>>1; }
static inline L mix(L z){ z+=0x9e3779b97f4a7c15ull; z=(z^(z>>30))*0xbf58476d1ce4e5b9ull; z=(z^(z>>27))*0x94d049bb133111ebull; return z^(z>>31); }
int main(int c,char**a){ int code=1494; for(int q=0;q<3;q++) for(int b=0;b<2;b++){ int k=2*q+b,v=code; for(int j=0;j<k;j++) v/=6; E[q][b]=v%6; }
  for(int N=14;N<=atoi(a[1]);N+=2){ unordered_set<L> R; int mw=0; for(L s=0;s<(1ull<<N);s++){ L x=s; while(R.insert(x).second){ mw=max(mw,64-__builtin_clzll(x|1)); x=F(x); } }
    int pl=0,ph=0,al=0,ah=0;
    for(int n=1;n<mw;n++){ unordered_map<L,L> hi; vector<L> lo(1ull<<n,0); for(L x:R){ lo[x&((1ull<<n)-1)]^=mix(x>>n); hi[x>>n]^=mix(x&((1ull<<n)-1)); }
      sort(lo.begin(),lo.end()); int nl=unique(lo.begin(),lo.end())-lo.begin(); unordered_set<L> hs; for(auto&p:hi) hs.insert(p.second); int nh=hs.size()+(hi.size()<(1ull<<(mw-n))?1:0);
      if(nl>pl){pl=nl;al=n;} if(nh>ph){ph=nh;ah=n;} }
    printf("N %2d widest %d: peak low-to-high %d (cut %d), peak high-to-low %d (cut %d)\n",N,mw,pl,al,ph,ah); fflush(stdout); } }
