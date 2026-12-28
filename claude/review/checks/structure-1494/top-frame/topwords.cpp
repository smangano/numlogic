// 1494, wide random inputs, after T ticks: the K bits below the top one, read downward. Lists how many distinct K-bit words occur,
// for each j the number of distinct j-bit prefixes, and the most frequent words with the share of G among next moves.
#include <bits/stdc++.h>
using namespace std;
static const int NX[3][2]={{0,1},{2,0},{0,0}}, EM[3][2]={{0,1},{1,0},{1,0}};
int main(int c,char**a){ int n=atoi(a[1]); long S=atol(a[2]); int K=atoi(a[3]), TM=atoi(a[4]);
  map<unsigned,pair<long,long>> cnt; mt19937_64 R(777); vector<unsigned char> x(n+2*TM+8), y(n+2*TM+8);
  for(long s=0;s<S;s++){ int w=n; for(int i=0;i<n-1;i++) x[i]=R()&1; x[n-1]=1;
    for(int t=0;t<=TM;t++){ int q=0,m=0; for(int i=0;i<w;i++){ int b=x[i]; y[m++]=EM[q][b]; q=NX[q][b]; }
      while(q){ y[m++]=EM[q][0]; q=NX[q][0]; } while(m>0&&y[m-1]==0) m--; int nw=m-1;
      if(t==TM){ unsigned v=0; for(int j=1;j<=K;j++) v=2*v+x[w-1-j]; auto&p=cnt[v]; p.first++; if(nw==w+1) p.second++; }
      for(int i=0;i<nw;i++) x[i]=y[i+1]; w=nw; } }
  printf("samples %ld, distinct %d-bit words below the top: %zu of %d\n",S,K,cnt.size(),1<<K);
  for(int j=1;j<=K;j++){ set<unsigned> s; for(auto&e:cnt) s.insert(e.first>>(K-j)); printf("%zu ",s.size()); } puts("= distinct prefixes by length");
  vector<pair<long,unsigned>> v; for(auto&e:cnt) v.push_back({e.second.first,e.first}); sort(v.rbegin(),v.rend());
  for(int i=0;i<40&&i<(int)v.size();i++){ string s; for(int j=K-1;j>=0;j--) s+=char('0'+((v[i].second>>j)&1)); printf("1%s  %.4f  G %.2f\n",s.c_str(),(double)v[i].first/S,(double)cnt[v[i].second].second/v[i].first); } }
