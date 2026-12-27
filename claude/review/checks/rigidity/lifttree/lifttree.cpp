// The lift tree of 1494's quotient system R (y -> g_A(y) or g_B(y), from 0), counted level by level.
// A chain of k lifts from the word 1, each with at most D ticks more than its parent, is the same thing as a path from 0 whose first arrivals
// at widths 1, 2, ..., k+1 are at most D ticks apart (project away j bits and strip the leading waits to recover level k - j).
// S_j = rows at their first arrival at width j+1, with the number of such paths. From S_j, follow both controls for up to D ticks below width j+2.
// Usage: lifttree D LEVELS CAP
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U; typedef uint64_t L;
static inline U G(int q,U y){ U o=0; int i=0; while(y||q){ int b=(int)(y&1); y>>=1; int e=q?!b:b; o|=(U)e<<i++; q=e?(q+1)%3:0; } return o>>1; }
static int W(U x){ L h=x>>64,l=x; return h?128-__builtin_clzll(h):l?64-__builtin_clzll(l):0; }
struct Hs{ size_t operator()(U x)const{ L z=((L)x^(L)(x>>64)*0xff51afd7ed558ccdull)*0x9e3779b97f4a7c15ull; return z^(z>>29);} };
typedef unordered_map<U,long double,Hs> M;
int main(int c,char**a){ int D=atoi(a[1]),K=atoi(a[2]); size_t CAP=atoll(a[3]); M S; S[1]=1; // level 0: the path 0 -> 1
  printf("D = %d. level: distinct rows, paths, log2(paths)/level, smallest gap used\n",D);
  for(int j=0;j<K;j++){ M cur=S,nxt; int w=j+1,first=0; size_t peak=0;
    for(int t=1;t<=D&&!cur.empty();t++){ M nw; for(auto&[y,n]:cur) for(int q=0;q<2;q++){ U z=G(q,y); if(W(z)>w){ nxt[z]+=n; if(!first) first=t; } else nw[z]+=n; } cur.swap(nw); peak=max(peak,cur.size()); if(cur.size()>CAP){ printf("level %d: cap hit at tick %d\n",j+1,t); return 0; } }
    long double tot=0; for(auto&[y,n]:nxt) tot+=n; printf("level %3d: rows %9zu  paths %.4Le  rate %.3Lf  first gap %d  peak %zu\n",j+1,nxt.size(),tot,tot>0?log2l(tot)/(j+1):0,first,peak); fflush(stdout); if(nxt.empty()){ puts("extinct"); return 0; } S.swap(nxt); if(S.size()>CAP){ puts("row cap"); return 0; } } }
