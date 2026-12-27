// 1494, width-N problem with ceiling c: a lower bound on the states that EVERY closed safe set needs at cut n.
// Two low words L, L' (n bits) conflict if some high word H has L + 2^n H reached from a seed below 2^N and L' + 2^n H
// eventually passing c bits. Any closed safe set containing the starts must accept the first row and reject the second,
// so a reader of the row low to high must be in different states after L and after L'. A clique of conflicts is thus a
// lower bound at that cut for every closed safe set, however enlarged. Cliques are found greedily (a valid lower bound).
// Usage: cutclique Nmin Nmax [ceiling: tight (default) or 2n1]
#include <bits/stdc++.h>
using namespace std; typedef uint64_t L;
static int E[3][2];
static inline L F(L x){ L out=0; int q=0,i=0; while(x||q){ int b=x&1; x>>=1; int e=E[q][b]; out|=(L)(e&1)<<i; i++; q=e>>1; } return out>>1; }
static inline int W(L x){ return x?64-__builtin_clzll(x):0; }
static unordered_map<L,char> memo; static int C;
static bool bad(L x){ vector<L> path; unordered_set<L> on; char r=1; L y=x; for(;;){ auto it=memo.find(y); if(it!=memo.end()){ r=it->second; break; } if(W(y)>C){ r=2; break; } if(!on.insert(y).second){ r=1; break; } path.push_back(y); y=F(y); } for(L z:path) memo[z]=r; return r==2; }
int main(int c,char**a){ int code=1494; for(int q=0;q<3;q++) for(int b=0;b<2;b++){ int k=2*q+b,v=code; for(int j=0;j<k;j++) v/=6; E[q][b]=v%6; }
  int N0=atoi(a[1]),N1=atoi(a[2]); bool two=c>3&&string(a[3])=="2n1";
  for(int N=N0;N<=N1;N++){ unordered_set<L> R; int mw=0; for(L s=0;s<(1ull<<N);s++){ L x=s; while(R.insert(x).second){ mw=max(mw,W(x)); x=F(x); } }
    C=two?2*N+1:mw; memo.clear(); printf("N %2d ceiling %d: largest conflict clique by cut n = 1..%d:",N,C,min(N+4,13)); 
    for(int n=1;n<=min(N+4,13);n++){ size_t V=1ull<<n, Wd=(V+63)/64; vector<vector<L>> adj(V,vector<L>(Wd,0)); unordered_map<L,vector<L>> byH; for(L y:R) byH[y>>n].push_back(y&(V-1));
      for(auto&[H,As]:byH){ vector<L> Am(Wd,0),Bm(Wd,0); vector<L> Bs; for(L l:As) Am[l>>6]|=1ull<<(l&63); for(L l=0;l<V;l++) if(bad(l+(H<<n))){ Bs.push_back(l); Bm[l>>6]|=1ull<<(l&63); }
        if(Bs.empty()) continue; for(L x:As) for(size_t w=0;w<Wd;w++) adj[x][w]|=Bm[w]; for(L x:Bs) for(size_t w=0;w<Wd;w++) adj[x][w]|=Am[w]; }
      for(L v=0;v<V;v++) adj[v][v>>6]&=~(1ull<<(v&63));
      int best=1; for(L s=0;s<V;s++){ vector<L> cand=adj[s]; int sz=1; for(;;){ int bv=-1,bd=-1; for(size_t w=0;w<Wd;w++) for(L m=cand[w];m;m&=m-1){ L v=w*64+__builtin_ctzll(m); int d=0; for(size_t u=0;u<Wd;u++) d+=__builtin_popcountll(adj[v][u]&cand[u]); if(d>bd){bd=d;bv=v;} } if(bv<0) break; sz++; for(size_t w=0;w<Wd;w++) cand[w]&=adj[bv][w]; } best=max(best,sz); }
      printf(" %d",best); fflush(stdout); }
    puts(""); } }
