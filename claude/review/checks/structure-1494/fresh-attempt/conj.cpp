// For every three-state table M (all 46,656) and both parity conventions: the unique bit-by-bit reversible
// translation h with h(F_1494(x)) = F_M(h(x)).  Count the distinct sections of h (memory needed).
#include <cstdio>
#include <vector>
#include <cstdint>
#include <set>
#include <map>
#include <string>
#include <algorithm>
#include <cstring>
using namespace std;
typedef uint32_t u32;
int N=14,K=6;
struct Mch{int nx[3][2],out[3][2];};
Mch dec(int code){Mch m;for(int q=0;q<3;q++)for(int b=0;b<2;b++){int v=code%6;code/=6;m.nx[q][b]=v>>1;m.out[q][b]=v&1;}return m;}
// permutive on reachable states?
bool perm(const Mch&m){bool seen[3]={0,0,0};int st[8],n=0;for(int b=0;b<2;b++){int q=m.nx[0][b];if(!seen[q]){seen[q]=1;st[n++]=q;}}
 for(int i=0;i<n;i++){int q=st[i];if(m.out[q][0]==m.out[q][1])return false;for(int b=0;b<2;b++){int r=m.nx[q][b];if(!seen[r]){seen[r]=1;st[n++]=r;}}}return true;}
inline u32 F(const Mch&m,u32 x,int n){int q=m.nx[0][x&1];u32 y=0;for(int i=1;i<n;i++){int b=(x>>i)&1;y|=(u32)m.out[q][b]<<(i-1);q=m.nx[q][b];}return y;}
void Q(const Mch&m,vector<u32>&t){ // parity word of every residue, by recursion on width
  t.assign(1u<<N,0);
  // width n: Q_n(x) = (x&1) | Q_{n-1}(F(x))<<1
  vector<u32> prev(1,0),cur;
  for(int n=1;n<=N;n++){cur.assign(1u<<n,0);for(u32 x=0;x<(1u<<n);x++){cur[x]=(x&1)|(prev[F(m,x,n)]<<1);}prev.swap(cur);}
  t=prev;}
int main(int c,char**v){int base=c>1?atoi(v[1]):1494;N=c>2?atoi(v[2]):12;K=c>3?atoi(v[3]):5;int lim=c>4?atoi(v[4]):40;
 int only=c>5?atoi(v[5]):-1;
 Mch b=dec(base);vector<u32>qb;Q(b,qb);u32 mask=(1u<<N)-1;
 int tested=0;map<int,int> hist;
 for(int code=0;code<46656;code++){ if(only>=0&&code!=only)continue; Mch m=dec(code);if(!perm(m))continue;tested++;
  vector<u32>qm;Q(m,qm);vector<u32>inv(1u<<N);for(u32 x=0;x<=mask;x++)inv[qm[x]]=x;
  for(int fl=0;fl<2;fl++){
    // h = Qm^{-1} (V) Qb
    int M=N-K; set<vector<u32>> S; vector<int> cnt;
    for(int k=0;k<=K;k++){ for(u32 u=0;u<(1u<<k);u++){vector<u32> s(1u<<M);for(u32 w=0;w<(1u<<M);w++){u32 x=u|(w<<k);u32 y=inv[(qb[x]^(fl?mask:0))&mask];s[w]=(y>>k)&((1u<<M)-1);}S.insert(s);} cnt.push_back(S.size()); if((int)S.size()>lim)break;}
    if((int)cnt.size()==K+1 && (int)S.size()<=lim){printf("M=%d flip=%d sections by depth:",code,fl);for(int z:cnt)printf(" %d",z);printf("\n");}
    hist[min((int)S.size(),lim+1)]++;
  }}
 fprintf(stderr,"tables tested %d\n",tested);
}
