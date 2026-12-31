#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
int n=4,nx[8][2],ou[8][2];
static inline int width(u128 x){int w=0;while(x){w++;x>>=1;}return w;}
static u128 step(u128 x){int q=0,i=0;u128 y=0;
  while(x>>i){int b=(x>>i)&1;if(ou[q][b]&&i>0)y|=(u128)1<<(i-1);q=nx[q][b];i++;}
  for(int k=0;k<n;k++){if(ou[q][0]&&i>0)y|=(u128)1<<(i-1);q=nx[q][0];i++;}
  return y;}
static int rise(u128 x){int w0=width(x);u128 tort=x,h=x;long pw=1,lam=1,t=0;int mw=w0;
  do{ if(pw==lam){tort=h;pw*=2;lam=0;} h=step(h);lam++;t++;int w=width(h);if(w>mw)mw=w;if(w>124)return 999;if(t>20000)return -1;}while(tort!=h);
  return mw-w0;}
static u128 seed(int head,int g,int L,int K){ // low-first: head bit (optional), g repeated K times (L bits each, low-first = bit i of g), then a final 1
  u128 x=0;int pos=0; if(head){x|=1;pos=1;}
  for(int k=0;k<K;k++)for(int i=0;i<L;i++){ if((g>>i)&1) x|=(u128)1<<pos; pos++; }
  x|=(u128)1<<pos; return x;}
int main(int argc,char**argv){n=atoi(argv[1]);FILE*f=fopen(argv[2],"r");long code;
  while(fscanf(f,"%ld",&code)==1){long c=code;for(int q=0;q<n;q++)for(int b=0;b<2;b++){int v=c%(2*n);c/=2*n;nx[q][b]=v/2;ou[q][b]=v&1;}
    int best=-99,bg=0,bL=0,bh=0,r1b=0,r2b=0,esc=0;
    for(int L=1;L<=4&&!esc;L++)for(int g=0;g<(1<<L)&&!esc;g++)for(int head=0;head<2;head++){
      int K1=20/L,K2=44/L; int r1=rise(seed(head,g,L,K1)); int r2=rise(seed(head,g,L,K2));
      if(r1==999||r2==999){esc=1;break;} if(r1<0||r2<0)continue;
      if(r2-r1>best){best=r2-r1;bg=g;bL=L;bh=head;r1b=r1;r2b=r2;}}
    printf("%ld %d %d %d %d %d %d %d\n",code,esc,best,r1b,r2b,bh,bL,bg);}
}
