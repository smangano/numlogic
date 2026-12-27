// Witness search: 1494 where the lowest bit may be flipped after any tick. Beam search for a path of growing width.
// Usage: beam seed target beam ticks rngseed  -> prints "seed s flips <01...>" (flip decision applied to the row before each tick)
#include <bits/stdc++.h>
using namespace std; typedef uint64_t L; const int K=16; struct R{ array<L,K> w; };
static R F(const R&x,int W,int&nw){ R o; o.w.fill(0); int q=0; int i=0; for(;i<W||q;i++){ int b=i<K*64?(x.w[i>>6]>>(i&63))&1:0; int e=q==0?b:!b; if(e&&i) o.w[(i-1)>>6]|=1ull<<((i-1)&63); q=e?(q+1)%3:0; } nw=0; for(int j=K-1;j>=0;j--) if(o.w[j]){ nw=j*64+64-__builtin_clzll(o.w[j]); break; } return o; }
int main(int c,char**a){ L seed=atoll(a[1]); int target=atoi(a[2]),M=atoi(a[3]),T=atoi(a[4]); mt19937_64 g(atoi(a[5])); vector<R> cur(1); cur[0].w.fill(0); cur[0].w[0]=seed; vector<int> cw{64-__builtin_clzll(seed)}; vector<vector<pair<int,char>>> par;
  for(int t=1;t<=T;t++){ struct C{R r;int w;int p;char f;L k;}; vector<C> n; n.reserve(2*cur.size()); for(size_t i=0;i<cur.size();i++) for(int f=0;f<2;f++){ R x=cur[i]; x.w[0]^=f; int w=max(cw[i],1); C q; q.r=F(x,w,q.w); q.p=i; q.f=f; L h=0; for(L z:q.r.w) h=(h^z)*0x9e3779b97f4a7c15ull,h^=h>>31; q.k=h; n.push_back(q); }
    sort(n.begin(),n.end(),[](auto&x,auto&y){return x.w!=y.w?x.w>y.w:x.k<y.k;}); n.erase(unique(n.begin(),n.end(),[](auto&x,auto&y){return x.k==y.k;}),n.end());
    if((int)n.size()>M) n.resize(M); cur.clear(); cw.clear(); par.push_back({}); for(auto&q:n){ cur.push_back(q.r); cw.push_back(q.w); par.back().push_back({q.p,q.f}); }
    if(t%200==0) fprintf(stderr,"tick %d widest %d narrowest kept %d\n",t,cw[0],cw.back());
    if(cw[0]>=target||t==T){ string s; int i=0; for(int u=t-1;u>=0;u--){ s+=char('0'+par[u][i].second); i=par[u][i].first; } reverse(s.begin(),s.end()); printf("seed %llu width %d ticks %d flips %s\n",(unsigned long long)seed,cw[0],t,s.c_str()); return 0; } } }
