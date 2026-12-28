// 1494: influence of the bit at depth j below the top on the largest climb M = max_{t<=T} (width_t - width_0), M >= 0.
// For each random n-bit input and each depth j: flip that bit, rerun, compare. Reports P(M changes), mean |2^{th M} - 2^{th M'}| / mean 2^{th M}
// for th = 1/4 and 1/2, and P(M >= 1), mean M.
#include <bits/stdc++.h>
using namespace std;
static const int NX[3][2]={{0,1},{2,0},{0,0}}, EM[3][2]={{0,1},{1,0},{1,0}};
static int T; static vector<unsigned char> y;
static int climb(vector<unsigned char> x,int w){ int w0=w,M=0; x.resize(w+2*T+8); for(int t=0;t<T;t++){ int q=0,m=0; for(int i=0;i<w;i++){int b=x[i]; y[m++]=EM[q][b]; q=NX[q][b];}
  while(q){y[m++]=EM[q][0]; q=NX[q][0];} while(m>0&&y[m-1]==0)m--; int nw=m-1; for(int i=0;i<nw;i++)x[i]=y[i+1]; w=nw; M=max(M,w-w0); if(w<w0-60) break; } return M; }
int main(int c,char**a){ int n=atoi(a[1]); long S=atol(a[2]); T=atoi(a[3]); y.resize(n+2*T+16); mt19937_64 R(99);
  vector<int> D={1,2,3,4,6,8,12,16,24,32,48,64,96,128,192}; vector<double> ch(D.size(),0),d4(D.size(),0),d2(D.size(),0); double s4=0,s2=0,p1=0,mm=0;
  for(long s=0;s<S;s++){ vector<unsigned char> x(n); for(int i=0;i<n-1;i++)x[i]=R()&1; x[n-1]=1; int M=climb(x,n); s4+=pow(2,.25*M); s2+=pow(2,.5*M); p1+=M>=1; mm+=M;
    for(size_t k=0;k<D.size();k++){ auto z=x; z[n-1-D[k]]^=1; int M2=climb(z,n); ch[k]+=M!=M2; d4[k]+=fabs(pow(2,.25*M)-pow(2,.25*M2)); d2[k]+=fabs(pow(2,.5*M)-pow(2,.5*M2)); } }
  printf("inputs %ld of %d bits, %d ticks (stop once 60 below start): P(M>=1) %.3f, mean M %.3f, mean 2^(M/4) %.3f, mean 2^(M/2) %.3f\n",S,n,T,p1/S,mm/S,s4/S,s2/S);
  for(size_t k=0;k<D.size();k++) printf("depth %3d: P(M changes) %.4f | relative change of 2^(M/4) %.4f | of 2^(M/2) %.4f\n",D[k],ch[k]/S,d4[k]/s4,d2[k]/s2); }
