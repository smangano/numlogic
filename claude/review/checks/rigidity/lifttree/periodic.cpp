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
  for(int j:{40,48,56,K}){ printf("level %d rows %zu; rows whose bits below the top T have period p (T: p:count ...):",j,S[j].size()); for(int T:{12,20,28}){ printf("  T=%d:",T); int n=j+1-T; for(int p=1;p<=n/3&&p<=20;p++){ long cnt=0; for(L x:S[j]){ L lo=x&((1ull<<n)-1); if(((lo^(lo>>p))&((1ull<<(n-p))-1))==0) cnt++; } if(cnt) printf(" %d:%ld",p,cnt); } } puts(""); } }
