// Lift tree of R with wait limit D (see lifttree.cpp): per level, the number of distinct rows and of distinct top-m bit patterns, m = 16, 24, 32, 40, 48.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U; typedef uint64_t L;
static inline U G(int q,U y){ U o=0; int i=0; while(y||q){ int b=(int)(y&1); y>>=1; int e=q?!b:b; o|=(U)e<<i++; q=e?(q+1)%3:0; } return o>>1; }
static int W(U x){ L h=x>>64,l=x; return h?128-__builtin_clzll(h):l?64-__builtin_clzll(l):0; }
struct Hs{ size_t operator()(U x)const{ L z=((L)x^(L)(x>>64)*0xff51afd7ed558ccdull)*0x9e3779b97f4a7c15ull; return z^(z>>29);} };
typedef unordered_set<U,Hs> Set;
int main(int c,char**a){ int D=atoi(a[1]),K=atoi(a[2]); Set S{1}; puts("level rows top16 top24 top32 top40 top48 shared_top_bits");
  for(int j=0;j<K;j++){ Set cur=S,nxt; int w=j+1; for(int t=0;t<D&&!cur.empty();t++){ Set nw; for(U y:cur) for(int q=0;q<2;q++){ U z=G(q,y); if(W(z)>w) nxt.insert(z); else nw.insert(z);} cur.swap(nw);} if(nxt.empty()){ puts("extinct"); break; } S.swap(nxt); int ww=j+2;
    printf("%d %zu",j+1,S.size()); for(int m:{16,24,32,40,48}){ if(m>ww){ printf(" -"); continue; } unordered_set<L> T; for(U y:S) T.insert((L)(y>>(ww-m))); printf(" %zu",T.size()); } int sh=0; for(;sh<ww;sh++){ int b=-1; bool same=true; for(U y:S){ int x=(int)((y>>(ww-1-sh))&1); if(b<0) b=x; else if(b!=x){ same=false; break; } } if(!same) break; } printf(" %d\n",sh); fflush(stdout); } }
