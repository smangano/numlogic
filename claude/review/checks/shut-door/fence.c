// fence CODE D : for each cut d<=D: exits, exits with an inside parent, longest inside backward chain,
// inside words that leak, narrowest leaking word; parent-count histogram over targets < 2^(D-6)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u; int nx[6],ot[6];
static int wd(u x){return x?64-__builtin_clzll(x):0;}
static u tick(u x){int q=0;u v=0;int n=wd(x)+2;for(int i=0;i<n;i++){int k=2*q+((x>>i)&1);q=nx[k];if(i&&ot[k])v|=1ull<<(i-1);}return v;}
int main(int c,char**a){int code=atoi(a[1]),D=atoi(a[2]);int v=code;for(int i=0;i<6;i++){int r=v%6;v/=6;nx[i]=r/2;ot[i]=r&1;}
 u N=1ull<<D;uint32_t*f=malloc(N*4),*dep=malloc(N*4);
 for(u x=0;x<N;x++){u y=tick(x);f[x]=y;}
 uint8_t*np=calloc(N,1);for(u x=0;x<N;x++)if(f[x]<N&&np[f[x]]<255)np[f[x]]++;
 u h[5]={0};for(u y=1;y<N>>6;y++)h[np[y]>4?4:np[y]]++;
 printf("%d parents(0,1,2,3,4+) of y<2^%d: %lu %lu %lu %lu %lu\n",code,D-6,h[0],h[1],h[2],h[3],h[4]);
 for(int d=2;d<=D;d++){u L=1ull<<d;uint8_t*ip=calloc(L,1);u ex=0,exp=0,leak=0;int mw=99,mdep=0;
  for(u x=0;x<L;x++){dep[x]=0xffffffff;if(f[x]<L)ip[f[x]]=1;}
  // steps to leave; 0xfffffffe = stays
  uint32_t*st=malloc(4*L);
  for(u x=0;x<L;x++){if(dep[x]!=0xffffffff)continue;u y=x;int s=0;while(y<L&&dep[y]==0xffffffff){dep[y]=0xfffffffd;st[s++]=y;y=f[y];}
   uint32_t r=y>=L?0:dep[y];if(r==0xfffffffd)r=0xfffffffe;
   while(s--){if(r<0xfffffff0)r++;dep[st[s]]=r;}}
  for(u x=0;x<L;x++){if(f[x]>=L){ex++;exp+=ip[x];}if(dep[x]<0xfffffff0){leak++;if(dep[x]>mdep)mdep=dep[x];int w=wd(x);if(w<mw)mw=w;}}
  printf(" d=%2d exits=%8lu with_inside_parent=%8lu leaks=%9lu (%.3f) longest=%5d narrowest_leaker=%2d margin=%d\n",d,ex,exp,leak,(double)leak/L,mdep,mw,d-mw);
  free(ip);free(st);}
}
