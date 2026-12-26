// Standstill: can a new disagreement stay inside K fixed ticks forever going down? By the wall law a fixed window loses nothing.
// Node after rows (u above w): for ticks t=0..K (tick 0 agrees, flips allowed at 1..K, tick K+1 agrees), w(t) and s(t)=u(t)^w(t+1), both tracks.
// Row z below: z(t+1)&(w(t)|z(t)) = s(t) for t=0..K. Next node: w'=z, s'(t)=w(t)^z(t+1).
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
int K,B; u32 M;
struct Set{ vector<u64> a; size_t n=0,m; Set(size_t c=1<<16):a(c,~0ull),m(c-1){} static u64 h(u64 x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);} 
  size_t find(u64 k)const{size_t i=h(k)&m;while(a[i]!=k&&a[i]!=~0ull)i=(i+1)&m;return i;} bool add(u64 k){if(n*10>a.size()*7){vector<u64> o;o.swap(a);a.assign(o.size()*2,~0ull);m=a.size()-1;for(u64 x:o)if(x!=~0ull)a[find(x)]=x;} size_t i=find(k);if(a[i]==k)return false;a[i]=k;n++;return true;} };
inline u64 pk(u32 w1,u32 s1,u32 w2,u32 s2){ u64 a=((u64)w1<<B)|s1,b=((u64)w2<<B)|s2; if(a>b)swap(a,b); return (a<<(2*B))|b; }
template<class F> void succ(u64 k,F f){ u32 s2=k&M,w2=(k>>B)&M,s1=(k>>(2*B))&M,w1=(k>>(3*B))&M;
  // DFS over t for z1,z2 bits 0..K+1, equal at 0 and K+1
  function<void(int,u32,u32)> go=[&](int t,u32 z1,u32 z2){ if(t>K){ u32 a=z1&M,b=z2&M; f(pk(a,w1^((z1>>1)&M),b,w2^((z2>>1)&M))); return; }
    int o1=((w1|z1)>>t)&1,o2=((w2|z2)>>t)&1,c1=s1>>t&1,c2=s2>>t&1; for(int x=0;x<2;x++){ if((x&o1)!=c1)continue; for(int y=0;y<2;y++){ if((y&o2)!=c2)continue; if(t==K&&x!=y)continue; go(t+1,z1|(x<<(t+1)),z2|(y<<(t+1))); } } };
  go(0,0,0); go(0,1,1); }
int main(int c,char**a){ K=atoi(a[1]); size_t cap=c>2?atoll(a[2]):150000000; B=K+1; M=(1u<<B)-1; Set R; vector<u64> q;
  // births: rows p,v agree; u differs. v over 0..K, u over 0..K+1
  for(u32 v=0;v<=M;v++)for(u32 u=0;u<(1u<<(K+2));u++)for(u32 d=2;d<(1u<<(K+1));d+=2){ u32 x=u^d; if(x<u)continue; // p(t)^v(t+1)=u(t+1)&(v(t)|u(t)), t=0..K
      if((((u>>1)&(v|u))^((x>>1)&(v|x)))&M)continue; u64 k=pk(u&M,v^((u>>1)&M),x&M,v^((x>>1)&M)); if(R.add(k))q.push_back(k);} size_t births=q.size();
  for(size_t h=0;h<q.size();h++){ succ(q[h],[&](u64 j){if(R.add(j))q.push_back(j);}); if(q.size()>cap){printf("K %d births %zu: over %zu states, stopped\n",K,births,cap);return 0;} }
  // longest path by levels: L_n = nodes with a path of n more rows
  vector<u32> pos(R.a.size()); for(size_t i=0;i<q.size();i++)pos[R.find(q[i])]=i; vector<int> dep(q.size(),-1),st(q.size(),0); // iterative DFS with cycle detection
  bool cyc=false; vector<pair<u32,u32>> stk; vector<vector<u32>> ch; vector<u32> best(q.size(),0);
  int longest=0; size_t bi=0; for(size_t i=0;i<births&&!cyc;i++) if(dep[i]<0){ stk.push_back({(u32)i,0}); ch.push_back({}); succ(q[i],[&](u64 j){ch.back().push_back(pos[R.find(j)]);}); st[i]=1;
     while(!stk.empty()){ auto&[x,n]=stk.back(); if(n<ch.back().size()){ u32 y=ch.back()[n++]; if(st[y]==1){cyc=true; printf("K %d CYCLE\n",K); size_t z=stk.size()-1; while(stk[z].first!=y)z--; printf("cycle length %zu rows after %zu rows from a birth\n",stk.size()-z,z); 
              for(auto&e:stk){u64 k=q[e.first]; u32 w2=(k>>B)&M,w1=(k>>(3*B))&M; for(int t=0;t<=K;t++)putchar((w1^w2)>>t&1?((w1>>t&1)?'#':'o'):((w1>>t&1)?'1':'0')); putchar(e.first==y?'<':' '); putchar('\n');} break;} if(st[y]==0){st[y]=1;stk.push_back({y,0});ch.push_back({});succ(q[y],[&](u64 j){ch.back().push_back(pos[R.find(j)]);});} }
       else { int d=0; for(u32 y:ch.back()) if(dep[y]+1>d){d=dep[y]+1;best[x]=y;} dep[x]=d; st[x]=2; stk.pop_back(); ch.pop_back(); } }
     if(dep[i]>longest){longest=dep[i];bi=i;} }
  if(!cyc){ printf("K %d births %zu states %zu: at most %d more rows\n",K,births,q.size(),longest); if(c>3){u32 x=bi; for(int r=0;r<=longest;r++){u64 k=q[x];u32 w2=(k>>B)&M,w1=(k>>(3*B))&M;for(int t=0;t<=K;t++)putchar((w1^w2)>>t&1?((w1>>t&1)?'#':'o'):((w1>>t&1)?'1':'0'));putchar('\n');x=best[x];}} }
}
