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
  int K=W-2; u32 D=1u<<K; u64 cnt=0;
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
    L.swap(Q); cnt-=rem; if(it<=10||it%5==0||!rem) {printf("rows %d live %llu\n",it,(unsigned long long)cnt);fflush(stdout);} if(!rem||!cnt)break; }
  // walk down from live nodes, prefer few flips; print one persistent disagreement
  u64 best=~0ull; int bf=99; for(u64 i=0;i<N;i++) if(get(i)){u32 du=(i&(D-1)),dv=(i>>K)&(D-1); int f=__builtin_popcount(du)+__builtin_popcount(dv); if(f<bf){bf=f;best=i;}}
  u64 i=best; int off=0; map<u64,int> seen; for(int r=0;r<60;r++){ u32 du=(i&(D-1))<<1,dv=((i>>K)&(D-1))<<1,u=(i>>(2*K))&M,v=(i>>(2*K+W))&M; 
    string s(40,' '); for(int b=0;b<W;b++){int p=12+off+b; if(p>=0&&p<40) s[p]=(du>>b&1)?((u>>b&1)?'#':'o'):((u>>b&1)?'1':'0');} printf("%3d %s%s\n",r,s.c_str(),seen.count(i)?"   <- repeats":""); if(seen.count(i)){printf("cycle of %d rows\n",r-seen[i]);break;} seen[i]=r;
    u64 nx=~0ull; int nf=99,ns=0; for(u32 w:S[(v<<W)|u]) for(u32 x:S[((v^dv)<<W)|(u^du)]){ u32 dw=w^x; if(dw&~I)continue; int f=__builtin_popcount(du)+__builtin_popcount(dw); if(f>=nf)continue; if(get(id(u,w,du,dw))){nx=id(u,w,du,dw);nf=f;ns=0;continue;}
      if(!((du|dw)&2)) for(u32 e=0;e<4;e++){u64 j=id((u>>1)|((e&1)<<(W-1)),(w>>1)|((e>>1)<<(W-1)),du>>1,dw>>1); if(get(j)){nx=j;nf=f;ns=1;break;}}
      if(f<nf&&!((du|dw)>>(W-2)&1)) for(u32 e=0;e<4;e++){u64 j=id(((u<<1)&M)|(e&1),((w<<1)&M)|(e>>1),(du<<1)&M,(dw<<1)&M); if(get(j)){nx=j;nf=f;ns=-1;break;}} }
    i=nx; off+=ns; }
}
