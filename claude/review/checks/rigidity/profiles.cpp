// 1494: one closed safe set for all widths. R_N = every row reached from a seed below 2^N. At a cut n <= N, the message
// for a low word L is its profile {H : L + 2^n H in R_N}. Profiles of one set extend for free: the profile of L + 2^n b at
// cut n+1 is {H' : 2H' + b in profile of L}. So the number of distinct profiles at each cut is an upper bound on the
// messages of a proof that extends deterministically from that cut to every width up to N, at any ceiling >= the widest row of R_N.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t L;
static int E[3][2];
static inline L F(L x){ L out=0; int q=0,i=0; while(x||q){ int b=x&1; x>>=1; int e=E[q][b]; out|=(L)(e&1)<<i; i++; q=e>>1; } return out>>1; }
static inline L mix(L z){ z+=0x9e3779b97f4a7c15ull; z=(z^(z>>30))*0xbf58476d1ce4e5b9ull; z=(z^(z>>27))*0x94d049bb133111ebull; return z^(z>>31); }
int main(int c,char**a){ int code=1494; for(int q=0;q<3;q++) for(int b=0;b<2;b++){ int k=2*q+b,v=code; for(int j=0;j<k;j++) v/=6; E[q][b]=v%6; }
  int Nmax=atoi(a[1]);
  for(int N=6;N<=Nmax;N+=(N<14?1:2)){ unordered_set<L> R; R.reserve(1<<(N+2)); int mw=0; for(L s=0;s<(1ull<<N);s++){ L x=s; while(R.insert(x).second){ mw=max(mw,64-__builtin_clzll(x|1)); x=F(x); } }
    printf("N %2d: rows %zu, widest %d | distinct profiles at cut n (n = 1..N):",N,R.size(),mw);
    for(int n=1;n<=N;n++){ vector<L> h(1ull<<n,0); for(L x:R) h[x&((1ull<<n)-1)]^=mix(x>>n); sort(h.begin(),h.end()); printf(" %zu",(size_t)(unique(h.begin(),h.end())-h.begin())); }
    puts(""); fflush(stdout); } }
