// mean change of the length N of the past word in one tick, over all words of length N (last symbol 1)
#include <cstdio>
#include <cstdint>
#include <cstdlib>
typedef unsigned __int128 u; typedef uint64_t U;
static uint8_t O[3][256],Nx[3][256],Oi[3][256],Ni[3][256];
static inline u G(u x){u y=0;int q=0;for(int i=0;i<16;i++){int b=(int)(x>>(8*i))&255; if(!q&&!(x>>(8*i)))break; y|=(u)O[q][b]<<(8*i);q=Nx[q][b];}return y;}
static inline u Gi(u x){u y=0;int q=0;for(int i=0;i<16;i++){int b=(int)(x>>(8*i))&255; if(!q&&!(x>>(8*i)))break; y|=(u)Oi[q][b]<<(8*i);q=Ni[q][b];}return y;}
static void NK(u y,int&N,int&K){N=0;K=0;while(y){int l=__builtin_ctzll(~(U)y); if(l>=63)l=63; y>>=l; y>>=1; N+=l+1;K++; y=Gi(y);} if(N)N--; /* last zero is not counted */ }
static long long n_[64],dN[64],dK[64],touch[64]; int M;
static void rec(u z,int d,int k){ int N,K; NK(G(z)>>1,N,K); n_[d]++; dN[d]+=N-d; dK[d]+=K-k; if(N!=d-1)touch[d]++; if(d==M)return; rec((z<<1)|1,d+1,k); rec(G(z)<<1,d+1,k+1);}
int main(int c,char**v){M=atoi(v[1]);
 for(int q=0;q<3;q++)for(int b=0;b<256;b++){int t=q,o=0;for(int i=0;i<8;i++){int z=(b>>i)&1;if(t==0){o|=z<<i;t=z?1:0;}else if(t==1){if(!z){o|=1<<i;t=2;}else t=0;}else{o|=(1-z)<<i;t=0;}}O[q][b]=o;Nx[q][b]=t;
   t=q;o=0;for(int i=0;i<8;i++){int z=(b>>i)&1;if(t==0){o|=z<<i;t=z?1:0;}else if(t==1){if(z){t=2;}else{o|=1<<i;t=0;}}else{o|=(1-z)<<i;t=0;}}Oi[q][b]=o;Ni[q][b]=t;}
 for(u x=1;x<100000;x++)if(Gi(G(x))!=x){puts("inverse wrong");return 1;}
 rec(1,1,1); for(int d=1;d<=M;d++)printf("%d %lld %lld %lld %lld\n",d,n_[d],dN[d],dK[d],touch[d]);}
