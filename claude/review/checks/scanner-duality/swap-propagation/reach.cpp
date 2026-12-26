// Edge speeds over states that a birth can reach. As edge.cpp, but first closes the set of edge states under all moves, starting from births
// (upper row agrees). Ticks further inside are unconstrained, so the reachable set is an over-approximation and the speed bounds are rigorous.
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
int main(int c,char**a){ bool right=a[1][0]=='R'; int K=atoi(a[2]),G=atoi(a[3]),T=atoi(a[4]); int W=K+G,J=K; u32 M=(1u<<W)-1,KD=1u<<K;
  vector<vector<vector<u32>>> S(J+1); for(int s=0;s<=J;s++){int w=W+s;u32 m=(1u<<w)-1;S[s].resize(1ull<<(2*w)); for(u32 u=0;u<=m;u++)for(u32 x=0;x<=m;x++){u32 v=((u>>1)^((x>>1)&(u|x)))&(m>>1);S[s][((u64)v<<w)|u].push_back(x);S[s][((u64)(v|(1u<<(w-1)))<<w)|u].push_back(x);}}
  int fs=right?0:G; u32 eb=right?(1u<<(K-1)):1u; u64 N=1ull<<(2*W+2*K);
  auto id=[&](u32 v,u32 u,u32 dv,u32 du){return ((((((u64)v<<W)|u)<<K)|(dv>>fs))<<K)|(du>>fs);};
  auto succ=[&](u64 i,auto f){ u32 du=(i&(KD-1))<<fs,dv=((i>>K)&(KD-1))<<fs,u=(i>>(2*K))&M,v=(i>>(2*K+W))&M;
    for(int s=0;s<J;s++){ int w=W+s; u32 E=1u<<s;  // edge moves outwards by s
      for(u32 e=0;e<E*E;e++){ u32 u1,v1,f1,g1; if(right){u1=u|((e%E)<<W);v1=v|((e/E)<<W);f1=du;g1=dv;} else {u1=(u<<s)|(e%E);v1=(v<<s)|(e/E);f1=du<<s;g1=dv<<s;}
        auto&P=S[s][((u64)v1<<w)|u1];auto&R=S[s][((u64)(v1^g1)<<w)|(u1^f1)];
        for(u32 x:P)for(u32 y:R){u32 d=x^y; if(right){ if(d>>(K+s))continue; if(!(((d|f1)>>s)&eb))continue; f(s,id(u1>>s,x>>s,f1>>s,d>>s)); }
          else { if(d&((1u<<G)-1))continue; if(!((d|f1)>>G&1))continue; u32 m=M; f(s,id(u1&m,x&m,f1&m,d&m)); } } } }
    if(!right) for(u32 e=0;e<16;e++){ int w=W+1; u32 u1=u|((e&1)<<W),v1=v|((e>>1&1)<<W),u2=(u^du)|((e>>2&1)<<W),v2=(v^dv)|((e>>3&1)<<W); auto&P=S[1][((u64)v1<<w)|u1];auto&R=S[1][((u64)v2<<w)|u2];
      for(u32 x:P)for(u32 y:R){u32 d=x^y,q=u1^u2; if((d|q)&((1u<<(G+1))-1))continue; if(!((d|q)>>(G+1)&1))continue; f(-1,id(u1>>1,x>>1,q>>1,d>>1));} } };
  vector<uint8_t> Z(N,0); vector<u64> q; for(u64 i=0;i<N;i++) if((i&eb)&&!((i>>K)&(KD-1))){ // births: inside the window the upper row agrees
      Z[i]=1;q.push_back(i);} size_t b0=q.size();
  for(size_t h=0;h<q.size();h++) succ(q[h],[&](int,u64 j){if(!Z[j]){Z[j]=1;q.push_back(j);}});
  u64 all=0; for(u64 i=0;i<N;i++) all+=(((i|(i>>K))&(KD-1))&eb)!=0;
  vector<int16_t> V(N,0),X(N,0); vector<int> tot(T+1); const int INF=20000;
  for(int it=1;it<=T;it++){ int mnB=INF; for(size_t h=0;h<b0;h++)mnB=min(mnB,(int)V[q[h]]);
    #pragma omp parallel for schedule(dynamic,256)
    for(size_t h=0;h<q.size();h++){ int b=J+mnB; succ(q[h],[&](int s,u64 j){b=min(b,s+(int)V[j]);}); X[q[h]]=min(b,INF); }
    V.swap(X); int m=INF; for(u64 i:q)m=min(m,(int)V[i]); tot[it]=m; }
  printf("%c K%d G%d: edge states %llu, reachable from births %zu; best total after %d/%d rows: %d/%d -> %s speed %.3f\n",a[1][0],K,G,(unsigned long long)all,q.size(),T/2,T,tot[T/2],tot[T],right?"least right-edge":"greatest left-edge",(right?1.0:-1.0)*(tot[T]-tot[T/2])/(T-T/2)); }
