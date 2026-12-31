// list canonical finitary n-state tables with the largest widening per tick (g-1 where g = last zero-step emitting a one)
#include <stdio.h>
#include <stdlib.h>
int n,nx[8][2],ou[8][2];
int main(int argc,char**argv){n=atoi(argv[1]);long total=1;for(int i=0;i<2*n;i++)total*=2*n;long cnt=0;long hist[8]={0};
  for(long code=0;code<total;code++){long c=code;for(int q=0;q<n;q++)for(int b=0;b<2;b++){int v=c%(2*n);c/=2*n;nx[q][b]=v/2;ou[q][b]=v&1;}
    int next=1,ok=1;for(int q=0;q<n&&ok;q++){if(q>=next){ok=0;break;}for(int b=0;b<2;b++){int t=nx[q][b];if(t>next){ok=0;break;}if(t==next)next++;}}
    if(!ok||next!=n)continue;
    for(int q=0;q<n&&ok;q++){int s=q;for(int i=0;i<n;i++)s=nx[s][0];for(int i=0;i<n;i++){if(ou[s][0])ok=0;s=nx[s][0];}}
    if(!ok)continue;
    int g=0;for(int q=0;q<n;q++){int s=q,last=0;for(int i=1;i<=2*n;i++){if(ou[s][0])last=i;s=nx[s][0];}
      // only states entered by a one-edge matter for widening
      int ent=0;for(int p=0;p<n;p++)if(nx[p][1]==q)ent=1; if(ent&&last>g)g=last;}
    cnt++;hist[g]++;if(g>=2)printf("%ld %d\n",code,g-1);}
  fprintf(stderr,"%ld tables;",cnt);for(int i=0;i<8;i++)if(hist[i])fprintf(stderr," g=%d:%ld",i,hist[i]);fprintf(stderr,"\n");}
