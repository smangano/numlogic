// 1494 on wide random inputs: the law of the row read from the top down ("environment seen from the top"), by tick.
// For ticks in a list: P(next move is G), and the empirical law of the first K bits below the top one.
// Output: per tick, P(G), entropy of the K-bit prefix, total variation distance to the law at the last listed tick,
// and the conditional entropies H(bit j | bits above) for j = 1..K (1.000 = looks fresh).
#include <bits/stdc++.h>
using namespace std;
static const int NX[3][2]={{0,1},{2,0},{0,0}}, EM[3][2]={{0,1},{1,0},{1,0}};
int main(int c,char**a){ int n=atoi(a[1]); long S=atol(a[2]); int K=atoi(a[3]); vector<int> T={0,1,2,3,5,8,12,20,40,80,160};
  int TM=T.back(); vector<vector<double>> cnt(T.size(),vector<double>(1<<K,0)); vector<double> g(T.size(),0);
  mt19937_64 R(12345); vector<unsigned char> x(n+2*TM+8), y(n+2*TM+8);
  for(long s=0;s<S;s++){ int w=n; for(int i=0;i<n-1;i++) x[i]=R()&1; x[n-1]=1; int ti=0;
    for(int t=0;t<=TM;t++){ // tick
      int q=0,m=0; for(int i=0;i<w;i++){ int b=x[i]; y[m++]=EM[q][b]; q=NX[q][b]; }
      int qtop; { // state when the top bit was read
        int qq=0; qtop=0; // recompute cheaply: track below
      }
      while(q){ y[m++]=EM[q][0]; q=NX[q][0]; }
      while(m>0&&y[m-1]==0) m--; int nw=m-1; // after dropping the lowest bit
      if(t==T[ti]){ int v=0; for(int j=1;j<=K;j++) v=2*v+x[w-1-j]; cnt[ti][v]++; if(nw==w+1) g[ti]++; ti++; }
      for(int i=0;i<nw;i++) x[i]=y[i+1]; w=nw; if(w<K+2){ fprintf(stderr,"too narrow\n"); return 1; } } }
  auto& L=cnt.back();
  for(size_t i=0;i<T.size();i++){ double H=0,tv=0; for(int v=0;v<(1<<K);v++){ double p=cnt[i][v]/S; if(p>0) H-=p*log2(p); tv+=fabs(p-L[v]/S); }
    printf("tick %3d  P(G) %.4f  H(%d bits) %.3f  TV to last %.3f  | H(bit j | above):",T[i],g[i]/S,K,H,tv/2);
    double prev=0; for(int j=1;j<=K;j++){ vector<double> m(1<<j,0); for(int v=0;v<(1<<K);v++) m[v>>(K-j)]+=cnt[i][v]/S; double h=0; for(double p:m) if(p>0) h-=p*log2(p); printf(" %.3f",h-prev); prev=h; } puts(""); } }
