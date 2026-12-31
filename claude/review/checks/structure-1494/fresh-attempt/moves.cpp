// ./moves n T : all n-digit starts, T ticks. The information (entropy, in bits) in the move pattern, and the most it could be if the mean gain were not negative.
#include <cstdio>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <thread>
using namespace std; typedef uint64_t u64;
// byte-wise scan tables
static int NXT[3][256]; static unsigned char OUTB[3][256];
static const int NX[3][2]={{0,1},{2,0},{0,0}}, OU[3][2]={{0,1},{1,0},{1,0}};
inline u64 G(u64 x){ int s=0; u64 y=0; int sh=0; while(x||s){ int b=x&255; y|=(u64)OUTB[s][b]<<sh; s=NXT[s][b]; x>>=8; sh+=8; if(sh>=64)break; } return y; }
int main(int c,char**v){ int n=atoi(v[1]),T=atoi(v[2]);
 for(int s=0;s<3;s++)for(int b=0;b<256;b++){int q=s,o=0;for(int i=0;i<8;i++){int d=b>>i&1;o|=OU[q][d]<<i;q=NX[q][d];}NXT[s][b]=q;OUTB[s][b]=o;}
 int nt=4; vector<vector<uint32_t>> H(nt,vector<uint32_t>(1u<<T,0)); vector<thread> th; u64 N=1ull<<(n-1);
 for(int k=0;k<nt;k++) th.emplace_back([&,k]{ for(u64 i=N/nt*k;i<N/nt*(k+1);i++){ u64 x=N+i; uint32_t m=0; int w=n; for(int t=0;t<T;t++){ x=G(x)>>1; int w2=64-__builtin_clzll(x|0); if(w2>w) m|=1u<<t; w=w2; } H[k][m]++; } });
 for(auto&t:th)t.join(); vector<double> p(1u<<T); for(uint32_t m=0;m<(1u<<T);m++){ double s=0; for(int k=0;k<nt;k++) s+=H[k][m]; p[m]=s/N; }
 // marginals on the first t moves
 vector<double> hh(T+1,0),ng(T+1,0); vector<u64> cnt(T+1,0); vector<double> q=p; for(int t=T;t>=1;t--){ double h=0,g=0; u64 c0=0; for(uint32_t m=0;m<(1u<<t);m++) if(q[m]>0){ h-=q[m]*log2(q[m]); c0++; g+=q[m]*__builtin_popcount(m);} hh[t]=h; cnt[t]=c0; ng[t]=g; vector<double> r(1u<<(t-1),0); for(uint32_t m=0;m<(1u<<t);m++) r[m&((1u<<(t-1))-1)]+=q[m]; q=r; }
 // largest entropy any law on the observed patterns can have if its mean gain is >= 0: min over L>=0 of log2 sum 2^(L*gain)
 { vector<char> on(1u<<T,0); for(uint32_t m=0;m<(1u<<T);m++) on[m]=p[m]>0; vector<double> cap(T+1,0),lam(T+1,0); for(int t=T;t>=1;t--){ vector<double> k(t+1,0); for(uint32_t m=0;m<(1u<<t);m++) if(on[m]) k[__builtin_popcount(m)]++; double best=1e9,bl=0; for(double L=0;L<=1.5;L+=0.005){ double z=0; for(int j=0;j<=t;j++) z+=k[j]*pow(2,L*(3*j-2*t)); if(log2(z)<best){best=log2(z);bl=L;} } cap[t]=best; lam[t]=bl; vector<char> r(1u<<(t-1),0); for(uint32_t m=0;m<(1u<<t);m++) r[m&((1u<<(t-1))-1)]|=on[m]; on=r; }
   for(int t=1;t<=T;t++) printf("n %d T %2d  cap on information if the mean gain is not negative %.4f  (per tick over the last three %.4f, L %.3f)  information measured %.4f (last three %.4f)\n",n,t,cap[t],t>3?(cap[t]-cap[t-3])/3:0,lam[t],hh[t],t>3?(hh[t]-hh[t-3])/3:0); }
 for(int t=1;t<=T;t++) printf("n %d T %2d words %8llu (x%.3f) H %.4f  dH %.4f  P(G at tick) %.4f\n",n,t,(unsigned long long)cnt[t],t>1?(double)cnt[t]/cnt[t-1]:0,hh[t],hh[t]-hh[t-1],ng[t]-ng[t-1]); }
