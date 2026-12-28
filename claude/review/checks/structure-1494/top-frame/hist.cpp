// 1494: exact counts of move histories (G/S) of the first L ticks over all inputs of n bits. Output: for each length l <= L and each history (bits: 1 = G), the count.
#include <bits/stdc++.h>
using namespace std;
static const int NX[3][2]={{0,1},{2,0},{0,0}}, EM[3][2]={{0,1},{1,0},{1,0}};
int main(int c,char**a){ int n=atoi(a[1]),L=atoi(a[2]); vector<vector<long>> cnt(L+1); for(int l=0;l<=L;l++) cnt[l].assign(1u<<l,0);
  vector<unsigned char> x(n+2*L+8),y(n+2*L+8);
  for(unsigned long v=0; v<(1ul<<(n-1)); v++){ int w=n; for(int i=0;i<n-1;i++) x[i]=(v>>i)&1; x[n-1]=1; unsigned h=0; cnt[0][0]++;
    for(int t=0;t<L;t++){ int q=0,m=0; for(int i=0;i<w;i++){int b=x[i]; y[m++]=EM[q][b]; q=NX[q][b];} while(q){y[m++]=EM[q][0]; q=NX[q][0];} while(m>0&&y[m-1]==0)m--; int nw=m-1;
      h=2*h+(nw==w+1); cnt[t+1][h]++; for(int i=0;i<nw;i++)x[i]=y[i+1]; w=nw; } }
  for(int l=0;l<=L;l++) for(unsigned h=0;h<(1u<<l);h++) if(cnt[l][h]) printf("%d %u %ld\n",l,h,cnt[l][h]); }
