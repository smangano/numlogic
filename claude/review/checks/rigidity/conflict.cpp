// 1494, the proposal's two-path conflicts at width n. Usage: conflict [tight]. Without an argument the ceilings are 2n and 2n+1;
// with "tight" the ceiling is the widest value actually reached from seeds below 2^n.
// R = every row reached from a seed below 2^n. For each high half H that occurs in R, try every low half L' and ask
// whether the orbit of L' + 2^n H ever exceeds c bits. A conflict needs a reached row and an overflowing row with the same H.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U; typedef uint64_t L;
static int E[3][2];
static inline U F(U x){ U out=0; int q=0,i=0; while(x||q){ int b=x&1; x>>=1; int e=E[q][b]; out|=(U)(e&1)<<i; i++; q=e>>1; } return out>>1; }
static inline int W(U x){ int w=0; while(x){ w++; x>>=1; } return w; }
static int maxw(U x,int stop){ unordered_set<L> seen; int m=W(x); while(seen.insert((L)x).second){ x=F(x); m=max(m,W(x)); if(m>stop) return m; } return m; }
int main(int argc,char**argv){ bool tight=argc>1&&string(argv[1])=="tight"; int code=1494; for(int q=0;q<3;q++) for(int b=0;b<2;b++){ int k=2*q+b,v=code; for(int j=0;j<k;j++) v/=6; E[q][b]=v%6; }
  for(int n=2;n<=14;n++){ unordered_set<L> R; for(L s=0;s<(1ull<<n);s++){ U x=s; while(R.insert((L)x).second) x=F(x); }
    map<L,vector<L>> byH; int mw=0; for(L y:R){ byH[y>>n].push_back(y&((1ull<<n)-1)); mw=max(mw,W(y)); }
    int MW=0; for(L y:R) MW=max(MW,W(y)); vector<int> cs=tight?vector<int>{MW}:vector<int>{2*n,2*n+1}; for(int c: cs){ long Hc=0, pairs=0, reachedL=0, overL=0, realOver=0; for(L y:R) if(W(y)>c) realOver++;
      for(auto&[H,Ls]:byH){ vector<char> reached(1ull<<n,0); for(L l:Ls) reached[l]=1; long ov=0, rc=0; for(L l=0;l<(1ull<<n);l++){ if(reached[l]) continue; if(maxw((U)l+((U)H<<n),c)>c) ov++; }
        if(ov){ Hc++; pairs+=ov*(long)Ls.size(); reachedL+=Ls.size(); overL+=ov; } }
      printf("n %2d ceiling %2d: reached rows %zu, widest %d, distinct high halves %zu, real overflows %ld | high halves with a conflict %ld, conflict pairs %ld\n",n,c,R.size(),mw,byH.size(),realOver,Hc,pairs); }
    fflush(stdout); } }
