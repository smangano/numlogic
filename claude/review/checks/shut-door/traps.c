// traps CODE D: width-nondecreasing tables. Per layer d: cycles inside layer, those whose basin holds a word entering from a narrower word,
// and number of narrower words that end there.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u; int nx[6],ot[6];
static int wd(u x){return x?64-__builtin_clzll(x):0;}
static u tick(u x){int q=0;u v=0;int n=wd(x)+2;for(int i=0;i<n;i++){int k=2*q+((x>>i)&1);q=nx[k];if(i&&ot[k])v|=1ull<<(i-1);}return v;}
int main(int c,char**a){int code=atoi(a[1]),D=atoi(a[2]);int v=code;for(int i=0;i<6;i++){int r=v%6;v/=6;nx[i]=r/2;ot[i]=r&1;}
 u N=1ull<<D;uint32_t*end=malloc(N*4);// end: min word of final cycle, or ffffffff if leaves [0,2^D)
 uint32_t*st=malloc(N*4);
 for(u x=0;x<N;x++)end[x]=0xfffffffe;
 for(u x=0;x<N;x++){if(end[x]!=0xfffffffe)continue;u y=x;u s=0;uint32_t r;
  while(1){if(y>=N){r=0xffffffff;break;}if(end[y]==0xfffffffd){u m=y,z=tick(y);while(z!=y){if(z<m)m=z;z=tick(z);}r=m;break;}
   if(end[y]!=0xfffffffe){r=end[y];break;}end[y]=0xfffffffd;st[s++]=y;y=tick(y);}
  while(s--)end[st[s]]=r;}
 u*nc=calloc(64,8),*fed=calloc(64,8),*narrow=calloc(64,8);uint8_t*hit=calloc(N,1);u down=0;
 for(u x=1;x<N;x++){if(tick(x)<N&&wd(tick(x))<wd(x))down++;if(end[x]==x)nc[wd(x)]++;if(end[x]<0xfffffff0&&wd(end[x])>wd(x)){narrow[wd(end[x])]++;if(!hit[end[x]]){hit[end[x]]=1;fed[wd(end[x])]++;}}}
 printf("%d width drops: %lu\n",code,down);
 for(int d=1;d<=D;d++)printf(" layer %2d: cycles %5lu fed_from_below %4lu narrower words ending here %lu\n",d,nc[d],fed[d],narrow[d]);
}
