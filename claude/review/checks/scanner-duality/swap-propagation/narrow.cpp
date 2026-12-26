// Can a disagreement between two columns-pairs stay inside a window of W-2 ticks forever, going down?
// Bit rule: w(t+1)&(u(t)|w(t)) = v(t)^u(t+1), rows v,u,w going down. Tracks agree at both window edges and outside.
// Node: v,u (track 1) and the flips dv,du. The window may move one tick either way at each row.
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
int W; u32 M,I; // I = interior mask
inline bool okrow(u32 v,u32 u,u32 w){ // t=0..W-2 ; bit t of rows
  return ((((w>>1)&(u|w)) ^ v ^ (u>>1)) & (M>>1))==0; }
vector<u64> live; inline u64 key(u32 v,u32 u,u32 dv,u32 du){ return (((((u64)v<<W)|u)<<W|dv)<<W)|du; }
int main(int c,char**a){ W=atoi(a[1]); int maxit=atoi(a[2]); M=(1u<<W)-1; I=M&~1u&~(1u<<(W-1));
  // index: v(W) u(W) dv(W-2) du(W-2)
  int B=4*W-4; auto id=[&](u32 v,u32 u,u32 dv,u32 du){return ((((((u64)v<<W)|u)<<(W-2))|(dv>>1))<<(W-2))|(du>>1);};
  u64 N=1ull<<B; vector<uint8_t> L((N+7)/8,0); auto get=[&](u64 i){return L[i>>3]>>(i&7)&1;};
  // successors list per (v,u): all w
  vector<vector<u32>> S(1u<<(2*W)); for(u32 v=0;v<=M;v++)for(u32 u=0;u<=M;u++)for(u32 w=0;w<=M;w++) if(okrow(v,u,w)) S[(v<<W)|u].push_back(w);
  int lastb=0; int K=W-2; u32 D=1u<<K; u64 cnt=0;
  for(u64 i=0;i<N;i++){u32 du=(i&(D-1))<<1,dv=((i>>K)&(D-1))<<1; if(dv|du){ u32 u=(i>>(2*K))&M,v=(i>>(2*K+W))&M; if(S[(v<<W)|u].size()&&S[((v^dv)<<W)|(u^du)].size()){L[i>>3]|=1<<(i&7);cnt++;} } }
  printf("W %d start %llu\n",W,(unsigned long long)cnt);
  for(int it=1;it<=maxit;it++){ u64 rem=0; vector<uint8_t> Q=L; 
    #pragma omp parallel for schedule(dynamic,1<<12) reduction(+:rem)
    for(u64 b=0;b<(u64)L.size();b++) if(L[b]) for(int z=0;z<8;z++) if(L[b]>>z&1){ u64 i=b*8+z; u32 du=(i&(D-1))<<1,dv=((i>>K)&(D-1))<<1,u=(i>>(2*K))&M,v=(i>>(2*K+W))&M; bool ok=false;
      for(u32 w:S[(v<<W)|u]){ for(u32 x:S[((v^dv)<<W)|(u^du)]){ u32 dw=w^x; if(dw&~I) continue; if(!(du|dw)) continue;
          // shift 0
          if(get(id(u,w,du,dw))){ok=true;break;}
          // window moves later (+1): drop bit 0, new common top bit; bit 1 must agree
          if(!((du|dw)&2)) for(u32 e=0;e<4&&!ok;e++){ u32 un=(u>>1)|((e&1)<<(W-1)),wn=(w>>1)|((e>>1)<<(W-1)); if(get(id(un,wn,du>>1,dw>>1)))ok=true; }
          if(!ok&&!((du|dw)>>(W-2)&1)) for(u32 e=0;e<4&&!ok;e++){ u32 un=((u<<1)&M)|(e&1),wn=((w<<1)&M)|(e>>1); if(get(id(un,wn,(du<<1)&M,(dw<<1)&M)))ok=true; }
          if(ok)break; } if(ok)break; }
      if(!ok){Q[b]&=~(1<<z);rem++;} }
    L.swap(Q); cnt-=rem; {u64 b0=0; for(u64 vu=0;vu<(1ull<<(2*W));vu++) for(u32 d=1;d<D;d++) if(get((vu<<(2*K))|d))b0++; if(b0) lastb=it; } if(it<=10||it%5==0||!rem) {printf("rows %d live %llu\n",it,(unsigned long long)cnt);fflush(stdout);} if(!rem||!cnt)break; }
  // births among live: dv=0
  map<u32,u64> births; map<int,u64> sz; for(u64 i=0;i<N;i++) if(get(i)){u32 du=(i&(D-1)),dv=(i>>K)&(D-1); if(!dv)births[du>>__builtin_ctz(du)]++; sz[__builtin_popcount(du)+__builtin_popcount(dv)]++;}
  printf("last row with a live birth: %d\n",lastb); printf("birth shapes still live:"); for(auto&p:births)printf(" %s:%llu",bitset<8>(p.first).to_string().c_str(),(unsigned long long)p.second); printf("\nflips in two rows:"); for(auto&p:sz)printf(" %d:%llu",p.first,(unsigned long long)p.second); puts("");
}
