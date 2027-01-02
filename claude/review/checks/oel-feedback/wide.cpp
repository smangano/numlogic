// R2 necessary condition. A finite-state relation with bounded fibres keeps width(x_t) <= width(y_s) + C.
// For a natural smaller partner y of x: the least C over all schedules in which y advances 0 or 1 tick per tick of x.
// Also: does a cycle contain a rise (kills R1), and the largest width span on a cycle (>=2 kills R4).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; int nx[3][2],ot[3][2]; int wd(U y){return y?64-__builtin_clzll(y):0;}
U tick(U y){int q=0,s=0;U r=0;while(y){int b=y&1;r|=(U)ot[q][b]<<s;q=nx[q][b];y>>=1;s++;}r|=(U)ot[q][0]<<s;r|=(U)ot[nx[q][0]][0]<<(s+1);return r>>1;}
vector<int> orb(U x,int T){vector<int> w;for(int t=0;t<T;t++){w.push_back(wd(x));if(wd(x)>60)break;x=tick(x);}return w;}
int need(const vector<int>&a,const vector<int>&b){vector<int> f(b.size(),999),g;f[0]=a[0]-b[0];for(size_t t=1;t<a.size();t++){g.assign(b.size(),999);for(size_t s=0;s<b.size();s++){int m=f[s];if(s)m=min(m,f[s-1]);if(m<999)g[s]=max(m,a[t]-b[s]);}f=g;}return *min_element(f.begin(),f.end());}
int main(int c,char**v){int k=atoi(v[1]);bool deep=atoi(v[2]);int z=k;for(int q=0;q<3;q++)for(int b=0;b<2;b++){int d=z%6;z/=6;nx[q][b]=d/2;ot[q][b]=d%2;}
 mt19937_64 g(11);printf("%d",k);for(int mode=0;mode<2;mode++){printf(mode?" | no partner":" partner x/2 may pause");for(int n:{16,24,32,40,48}){int w=-99;for(int i=0;i<1000;i++){U x=((U)1<<(n-1))|(g()&(((U)1<<(n-1))-1));auto a=orb(x,300);w=max(w,mode?need(a,vector<int>(1,n-1)):need(a,orb(x/2,300)));}printf(" %d:%d",n,w);}}puts("");}
