// Speed limits of the two edges of a disagreement, going down one row at a time (later ticks = right).
// State near an edge: rows v,u on both tracks, K ticks inside the disagreement and G common ticks outside. The far side is unconstrained,
// so min speed of the right edge and max speed of the left edge are rigorous bounds for every width (up to the jump cap J).
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
int main(int c,char**a){ bool right=a[1][0]=='R'; int K=atoi(a[2]),G=atoi(a[3]),J=atoi(a[4]),T=atoi(a[5]); int W=K+G; u32 M=(1u<<W)-1,KD=1u<<K;
  vector<vector<vector<u32>>> S(J+1); for(int s=0;s<=J;s++){int w=W+s;u32 m=(1u<<w)-1;S[s].resize(1ull<<(2*w)); for(u32 u=0;u<=m;u++)for(u32 x=0;x<=m;x++){u32 v=((u>>1)^((x>>1)&(u|x)))&(m>>1);S[s][((u64)v<<w)|u].push_back(x);S[s][((u64)(v|(1u<<(w-1)))<<w)|u].push_back(x);}}
  // flips live on K inside ticks: right edge -> positions 0..K-1 with edge at K-1, common K..K+G-1 ; left edge -> common 0..G-1, flips G..W-1, edge at G
  int fs=right?0:G; u32 eb=right?(1u<<(K-1)):1u; u64 N=1ull<<(2*W+2*K);
  auto id=[&](u32 v,u32 u,u32 dv,u32 du){return ((((((u64)v<<W)|u)<<K)|(dv>>fs))<<K)|(du>>fs);};
  const int INF=20000; vector<int16_t> V(N,INF),X; u64 n0=0; for(u64 i=0;i<N;i++) if(((i|(i>>K))&(KD-1))&eb){V[i]=0;n0++;}
  auto ext=[&](int k){int m=INF; for(u64 i=0;i<N;i++) if(V[i]<INF/2) m=min(m,(int)V[i]); return m;};
  int half=0; for(int it=1;it<=T;it++){ X.assign(N,INF); int mn=INF; for(auto z:V)mn=min(mn,(int)z);
    #pragma omp parallel for schedule(dynamic,2048)
    for(u64 i=0;i<N;i++){ if(!(((i|(i>>K))&(KD-1))&eb)) continue; u32 du=(i&(KD-1))<<fs,dv=((i>>K)&(KD-1))<<fs,u=(i>>(2*K))&M,v=(i>>(2*K+W))&M; int b=INF;
      if(right){ // cost = shift to the right, minimise
        for(int s=0;s<=J;s++){ if(s+mn>=b)break; int w=W+s; u32 E=1u<<s; for(u32 e=0;e<E*E;e++){u32 ue=u|((e%E)<<W),ve=v|((e/E)<<W); auto&P=S[s][((u64)ve<<w)|ue];auto&R=S[s][((u64)(ve^dv)<<w)|(ue^du)];
          for(u32 x:P)for(u32 y:R){u32 d=x^y; if(d>>(K+s))continue; if(!(((d|du)>>s)&eb))continue; int z=s+V[id(ue>>s,x>>s,(du>>s),(d>>s))]; if(z<b)b=z;}}}
        b=min(b,J+1+mn);
      } else { // left edge moves right by r (0 or 1) or left by s; maximise r => minimise -r
        // move right by 1: flips at edge vanish in rows u,w. window drops tick 0, gains an inside tick (both tracks free) on the right
        u32 E=2; for(u32 e=0;e<16;e++){ int w=W+1; if(J<1)break; u32 u1=u|((e&1)<<W),v1=v|((e>>1&1)<<W),u2=(u^du)|((e>>2&1)<<W),v2=(v^dv)|((e>>3&1)<<W); auto&P=S[1][((u64)v1<<w)|u1];auto&R=S[1][((u64)v2<<w)|u2];
          for(u32 x:P)for(u32 y:R){u32 d=x^y,f=u1^u2; if((d|f)&((1u<<(G+1))-1))continue; if(!((d|f)>>(G+1)&1))continue; int z=-1+V[id(u1>>1,x>>1,f>>1,d>>1)]; if(z<b)b=z;}}
        { auto&P=S[0][((u64)v<<W)|u];auto&R=S[0][((u64)(v^dv)<<W)|(u^du)]; for(u32 x:P)for(u32 y:R){u32 d=x^y; if(d&((1u<<G)-1))continue; if(!((d|du)>>G&1))continue; int z=V[id(u,x,du,d)]; if(z<b)b=z;} }
        b=min(b,1+mn); // any birth further left, relaxed
      }
      X[i]=b; }
    V.swap(X); if(it==T/2)half=ext(0); }
  int f=ext(0); printf("%c K%d G%d: best total after %d rows %d, after %d rows %d -> speed bound %.4f per row\n",a[1][0],K,G,T/2,half,T,f,(right?1.0:-1.0)*(f-half)/(T-T/2)); }
