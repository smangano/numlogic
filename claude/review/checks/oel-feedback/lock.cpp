// x against y=x/2, both ticked every step: largest width(x_t)-width(y_t) over all inputs of each width, then samples of wide inputs.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U; int nx[3][2],ot[3][2]; int wd(U y){unsigned long long h=y>>64,l=y;return h?128-__builtin_clzll(h):l?64-__builtin_clzll(l):0;}
U tick(U y){int q=0,s=0;U r=0;while(y){int b=(int)(y&1);r|=(U)ot[q][b]<<s;q=nx[q][b];y>>=1;s++;}r|=(U)ot[q][0]<<s;r|=(U)ot[nx[q][0]][0]<<(s+1);return r>>1;}
int go(U x,int T){U y=x>>1;int m=-99;for(int t=0;t<=T;t++){m=max(m,wd(x)-wd(y));if(wd(x)>120)return 999;x=tick(x);y=tick(y);}return m;}
int main(int c,char**v){int k=atoi(v[1]),z=k;for(int q=0;q<3;q++)for(int b=0;b<2;b++){int d=z%6;z/=6;nx[q][b]=d/2;ot[q][b]=d%2;}
 printf("%d all:",k);for(int n=2;n<=17;n++){int w=-99;for(U x=(U)1<<(n-1);x<(U)1<<n;x++)w=max(w,go(x,n<15?1500:400));printf(" %d:%d",n,w);}
 mt19937_64 g(3);printf(" | samples:");for(int n:{24,36,48,64}){int w=-99;for(int i=0;i<4000;i++){U r=((U)g()<<64)|g();U m=(((U)1<<(n-1))-1);w=max(w,go(((U)1<<(n-1))|(r&m),600));}printf(" %d:%d",n,w);}puts("");}
