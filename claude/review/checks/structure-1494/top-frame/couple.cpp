// 1494: two inputs that agree BELOW position n-d and have different random bits above (both of width n). Same lower part,
// different top. Do the two tops forget their difference?  Per tick: share of pairs whose move (G/S) agrees; mean depth below the top
// of the highest position at which the two rows differ when aligned at the bottom (-1 if widths differ); share with equal width.
#include <bits/stdc++.h>
using namespace std;
static const int NX[3][2]={{0,1},{2,0},{0,0}}, EM[3][2]={{0,1},{1,0},{1,0}};
struct Row{ vector<unsigned char> x,y; int w; int tick(){ int q=0,m=0; for(int i=0;i<w;i++){int b=x[i]; y[m++]=EM[q][b]; q=NX[q][b];}
  while(q){y[m++]=EM[q][0]; q=NX[q][0];} while(m>0&&y[m-1]==0)m--; int nw=m-1; for(int i=0;i<nw;i++)x[i]=y[i+1]; int d=nw-w; w=nw; return d; } };
int main(int c,char**a){ int n=atoi(a[1]),d=atoi(a[2]); long S=atol(a[3]); int T=atoi(a[4]); mt19937_64 R(4242);
  vector<double> agree(T,0), samew(T,0), depth(T,0), ident(T,0); Row A,B; A.x.resize(n+2*T+8);A.y=A.x;B.x=A.x;B.y=A.x;
  for(long s=0;s<S;s++){ for(int i=0;i<n-1;i++){ A.x[i]=R()&1; B.x[i]= i<n-d? A.x[i] : (R()&1); } A.x[n-1]=B.x[n-1]=1; A.w=B.w=n;
    for(int t=0;t<T;t++){ int ma=A.tick(), mb=B.tick(); if(ma==mb) agree[t]++; if(A.w==B.w){ samew[t]++; int hi=-1; for(int i=A.w-1;i>=0;i--) if(A.x[i]!=B.x[i]){hi=i;break;}
        if(hi<0) ident[t]++; else depth[t]+=A.w-1-hi; } } }
  for(int t=0;t<T;t++) if(t<12||t%10==9) printf("tick %3d: moves agree %.3f | same width %.3f | identical rows %.3f | mean depth of highest difference (same-width pairs) %.1f\n",t+1,agree[t]/S,samew[t]/S,ident[t]/S,depth[t]/max(1.0,samew[t]-ident[t])); }
