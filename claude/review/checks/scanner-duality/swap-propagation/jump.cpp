// Same question as glider.cpp, but the window may jump any distance between rows:
// only require that the flips of every two consecutive rows fit in K ticks.
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
int main(int c,char**a){ int K=atoi(a[1]),W=K+2; u32 M=(1u<<W)-1; u32 D=1u<<K; int B=2*W+2*K; u64 N=1ull<<B;
  vector<vector<vector<u32>>> S(K); for(int s=0;s<K;s++){int w=W+s; u32 m=(1u<<w)-1; S[s].resize(1ull<<(2*w));
    for(u32 u=0;u<=m;u++)for(u32 x=0;x<=m;x++){ u32 v=((u>>1)^((x>>1)&(u|x)))&(m>>1); S[s][((u64)v<<w)|u].push_back(x); S[s][((u64)(v|(1u<<(w-1)))<<w)|u].push_back(x);} }
  auto id=[&](u32 v,u32 u,u32 dv,u32 du){return ((((((u64)v<<W)|u)<<K)|(dv>>1))<<K)|(du>>1);};
  vector<uint8_t> L(N,0),Q; u64 cnt=0; u32 I=(D-1)<<1;
  for(u64 i=0;i<N;i++){u32 du=(i&(D-1))<<1,dv=((i>>K)&(D-1))<<1,u=(i>>(2*K))&M,v=(i>>(2*K+W))&M; if((dv|du)&&S[0][((u64)v<<W)|u].size()&&S[0][((u64)(v^dv)<<W)|(u^du)].size()){L[i]=1;cnt++;}}
  int last=0; for(int it=1;it<200;it++){ Q=L; u64 rem=0;
    #pragma omp parallel for schedule(dynamic,4096) reduction(+:rem)
    for(u64 i=0;i<N;i++) if(L[i]){ u32 du=(i&(D-1))<<1,dv=((i>>K)&(D-1))<<1,u=(i>>(2*K))&M,v=(i>>(2*K+W))&M; bool ok=false;
      for(int s=0;s<K&&!ok;s++){ int w=W+s; u32 E=1u<<s;
        if(!(du&~(I<<s))) for(u32 e=0;e<E*E&&!ok;e++){ u32 ue=u|((e%E)<<W),ve=v|((e/E)<<W); 
          auto&P=S[s][((u64)ve<<w)|ue];auto&R=S[s][((u64)(ve^dv)<<w)|(ue^du)]; for(u32 x:P){for(u32 y:R){u32 d=x^y; if(d&~(I<<s))continue; if(!(d|du))continue; if(L[id(ue>>s,x>>s,du>>s,d>>s)]){ok=true;break;}} if(ok)break;} }
        if(s&&!ok&&!((du<<s)&~I)) for(u32 e=0;e<E*E&&!ok;e++){ u32 ue=(u<<s)|(e%E),ve=(v<<s)|(e/E);
          auto&P=S[s][((u64)ve<<w)|ue];auto&R=S[s][((u64)(ve^(dv<<s))<<w)|(ue^(du<<s))]; for(u32 x:P){for(u32 y:R){u32 d=x^y; if(d&~I)continue; if(!(d|du))continue; if(L[id(ue&M,x&M,du<<s,d)]){ok=true;break;}} if(ok)break;} } }
      if(!ok){Q[i]=0;rem++;} }
    L.swap(Q); cnt-=rem; bool b=false; for(u64 vu=0;vu<(1ull<<(2*W))&&!b;vu++)for(u32 d=1;d<D;d++)if(L[(vu<<(2*K))|d]){b=true;break;} if(b)last=it; if(!rem||!cnt)break; }
  printf("K %d: persistent states %llu, a birth fits for at most %d more rows%s\n",K,(unsigned long long)cnt,last,last==199?" (cap)":"");
}
