#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int nx[3][2],ou[3][2],quiet[3];
static inline int wid(u128 x){int w=0;while(x){w++;x>>=1;}return w;}
u128 step(u128 x){int q=0,i=0;u128 y=0;while((x>>i)||!quiet[q]){int b=(x>>i)&1;int o=ou[q][b];q=nx[q][b];if(o&&i>0)y|=(u128)1<<(i-1);i++;}return y;}
int main(int c,char**v){long code=atol(v[1]);int N=atoi(v[2]);long cc=code;
 for(int q=0;q<3;q++)for(int b=0;b<2;b++){int t=cc%6;cc/=6;nx[q][b]=t/2;ou[q][b]=t&1;}
 for(int q=0;q<3;q++){int t=q,ok=1;for(int i=0;i<6;i++){ok&=ou[t][0]==0;t=nx[t][0];}quiet[q]=ok;}
 for(int n=4;n<=N;n++){int m=-99;uint64_t arg=0;int cap=0;
  for(uint64_t x=1ull<<(n-1);x<1ull<<n;x++){
   // Brent cycle detection with width tracking
   u128 tort=x,h=x;int pw=1,lam=1,e;long steps=0;
   h=step(h);
   while(tort!=h&&steps<100000){e=wid(h)-n;if(e>m){m=e;arg=x;} if(pw==lam){tort=h;pw*=2;lam=0;}h=step(h);lam++;steps++;}
   if(steps>=100000)cap++;
  }
  printf("%ld n=%d maxexcess=%d seed=%llu cap=%d\n",code,n,m,(unsigned long long)arg,cap);fflush(stdout);}
}
