// First-arrival rows S_j of R at wait limit D (as tops.cpp). By projection S_{j+1} is a subset of {2r, 2r+1 : r in S_j}: a binary tree read from the top bit.
// For e in {6,10,14}: follower set of r in S_j = { low e bits of x : x in S_{j+e}, x>>e == r }. Prints, per j, rows, rows with a follower, distinct
// follower sets, and the least w such that the low w bits of r determine the follower set (0 = not even the whole row below the 10 shared top bits... printed as -).
#include <bits/stdc++.h>
using namespace std; typedef uint64_t L;
static inline L G(int q,L y){ L o=0; int i=0; while(y||q){ int b=(int)(y&1); y>>=1; int e=q?!b:b; o|=(L)e<<i++; q=e?(q+1)%3:0; } return o>>1; }
static int W(L x){ return x?64-__builtin_clzll(x):0; }
int main(int c,char**a){ int D=atoi(a[1]),K=atoi(a[2]); vector<vector<L>> S(K+1); unordered_set<L> cur0{1}; S[0]={1};
  for(int j=0;j<K;j++){ unordered_set<L> cur(S[j].begin(),S[j].end()),nxt; int w=j+1; for(int t=0;t<D&&!cur.empty();t++){ unordered_set<L> nw; for(L y:cur) for(int q=0;q<2;q++){ L z=G(q,y); if(W(z)>w) nxt.insert(z); else nw.insert(z);} cur.swap(nw);} S[j+1].assign(nxt.begin(),nxt.end()); sort(S[j+1].begin(),S[j+1].end()); }
  // projection check
  long bad=0; for(int j=1;j<=K;j++) for(L x:S[j]) if(!binary_search(S[j-1].begin(),S[j-1].end(),x>>1)) bad++; printf("projection violations %ld\n",bad);
  for(int e:{6,10,14}){ printf("e=%d: level rows extendable distinct_follower_sets least_w\n",e);
    for(int j=16;j+e<=K;j+=4){ map<L,vector<L>> F; for(L x:S[j+e]) F[x>>e].push_back(x&((1ull<<e)-1)); map<vector<L>,int> id; unordered_map<L,int> f; for(auto&kv:F){ auto it=id.emplace(kv.second,(int)id.size()).first; f[kv.first]=it->second; }
      int lw=-1; for(int w=1;w<=j+1;w++){ unordered_map<L,int> g; bool ok=true; L m=w>=64?~0ull:((1ull<<w)-1); for(L r:S[j]){ auto it=f.find(r); int v=it==f.end()?-1:it->second; auto p=g.emplace(r&m,v); if(!p.second&&p.first->second!=v){ ok=false; break; } } if(ok){ lw=w; break; } }
      printf("%d %zu %zu %zu %d\n",j,S[j].size(),F.size(),id.size(),lw); fflush(stdout); } } }
