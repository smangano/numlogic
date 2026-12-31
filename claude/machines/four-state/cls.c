#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
int n=4,nx[8][2],ou[8][2];
static inline int width(u128 x){int w=0;while(x){w++;x>>=1;}return w;}
static u128 step(u128 x){int q=0,i=0;u128 y=0;
  while(x>>i){int b=(x>>i)&1;if(ou[q][b]&&i>0)y|=(u128)1<<(i-1);q=nx[q][b];i++;}
  for(int k=0;k<n;k++){if(ou[q][0]&&i>0)y|=(u128)1<<(i-1);q=nx[q][0];i++;}
  return y;}
int main(int argc,char**argv){n=atoi(argv[1]);FILE*f=fopen(argv[2],"r");long code;int N=atoi(argv[3]);
  while(fscanf(f,"%ld",&code)==1){long c=code;for(int q=0;q<n;q++)for(int b=0;b<2;b++){int v=c%(2*n);c/=2*n;nx[q][b]=v/2;ou[q][b]=v&1;}
    int nesc=0,ntime=0,maxrise=0,run=0;
    for(u128 x=1;x<((u128)1<<N);x++){int w0=width(x);
      u128 tort=x,h=x;long pw=1,lam=1;int mw=w0;long t=0;int res=0,streak=0,pw_=w0;
      do{ if(pw==lam){tort=h;pw*=2;lam=0;} h=step(h);lam++;t++;int w=width(h);
          if(w>pw_){streak++; if(streak>run)run=streak;} else streak=0; pw_=w;
          if(w>mw)mw=w; if(w>100){res=1;break;} if(t>3000){res=2;break;} }while(tort!=h);
      if(res==1)nesc++; else if(res==2)ntime++; else if(mw-w0>maxrise)maxrise=mw-w0;
      if(nesc>3)break;}
    printf("%ld %d %d %d %d\n",code,nesc,ntime,maxrise,run);}
}
