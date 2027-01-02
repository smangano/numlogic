#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U; int nx[3][2],ot[3][2];
int wid(U y){int w=0;while(y){w++;y>>=1;}return w;}
U tick(U y){int q=0,s=0;U r=0;while(y){int b=(int)(y&1);r|=(U)ot[q][b]<<s;q=nx[q][b];y>>=1;s++;}r|=(U)ot[q][0]<<s;r|=(U)ot[nx[q][0]][0]<<(s+1);return r>>1;}
int main(int c,char**v){int x=atoi(v[1]);printf("%d:",x);for(int q=0;q<3;q++)for(int b=0;b<2;b++){int d=x%6;x/=6;nx[q][b]=d/2;ot[q][b]=d%2;}
 mt19937_64 g(1); for(int n:{4,7,10,13,24,40}){int best=-99;long N=n<=13?1L<<n:3000;for(long i=0;i<N;i++){U y=n<=13?(U)i:(U)(g()>>(64-n));if(n>13)y|=(U)1<<(n-1);U s=y;
   for(int t=0;t<300;t++){y=tick(y);int w=wid(y);if(w>best)best=w;if(w>120)break;if(y==s)break;}}printf(" %d>+%d",n,best-n);}puts("");}
