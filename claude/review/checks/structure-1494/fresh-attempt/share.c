// share of n-bit starts that end on the escaping orbit of F' (they reach 3*2^k, k>=7), against the true machine
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u;
static uint64_t s=88172645463325252ULL; static uint64_t rn(){s^=s<<13;s^=s>>7;s^=s<<17;return s*2685821657736338717ULL;}
static uint8_t O[3][256],N[3][256];
static int len(u x){uint64_t h=x>>64;return h?128-__builtin_clzll(h):(uint64_t)x?64-__builtin_clzll((uint64_t)x):0;}
static u F(u x){u y=0;int q=0;for(int i=0;i<16;i++){int b=(int)(x>>(8*i))&255;y|=(u)O[q][b]<<(8*i);q=N[q][b];}return y>>1;}
int main(int c,char**v){int n=atoi(v[1]);long M=atol(v[2]);s+=n*7919ULL;
 for(int q=0;q<3;q++)for(int b=0;b<256;b++){int t=q,o=0;for(int i=0;i<8;i++){int z=(b>>i)&1;if(t==0){o|=z<<i;t=z?1:0;}else if(t==1){if(!z){o|=1<<i;t=2;}else t=0;}else{o|=(1-z)<<i;t=0;}}O[q][b]=o;N[q][b]=t;}
 long esc=0,un=0; for(long j=0;j<M;j++){u x=((u)rn()<<64)|rn(); x&=(((u)1<<n)-1);x|=(u)1<<(n-1);
  u tort=x;long lam=0,pw=1;int e=0;for(long t=0;t<100000;t++){ if(len(x)>120){e=2;break;}
    u y=F(x); if(y){int k=0;u z=y;while(!(z&1)){z>>=1;k++;} if(z==933)y=(u)3<<(k+8);else if(z==3&&k>=8)y=(u)933<<(k-8); if(y&&!e){u z2=y;int k2=0;while(!(z2&1)){z2>>=1;k2++;} if(z2==3&&k2>=7){e=1;break;}}}
    x=y; if(x==tort)break; if(++lam==pw){tort=x;pw*=2;lam=0;} }
  if(e==1)esc++; if(e==2)un++; }
 printf("n=%d starts %ld: on the escaping orbit %.4f%% (left 120 bits otherwise: %ld)\n",n,M,100.0*esc/M,un);}
