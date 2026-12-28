// 11286: self-similarity search (Sal's yes of 28 Dec 08:32 UTC). Seeds: 11 and 2^k, k = 1..KMAX.
// Table (next, emit): A: 0->(A,0) 1->(B,1); B: 0->(A,1) 1->(C,0); C: 0->(B,0) 1->(A,1). Scan low to high from A, continue on high zeros, drop the first emission.
// For each seed: follow the orbit until it returns to the seed (cycle), or the width reaches WMAX, or TMAX ticks pass.
// Record the row when the width first reaches 64, 128, ..., WMAX. For each pair of recorded rows report the common top (bits from the
// highest one down) and common bottom (from bit 0 up); for each recorded row the longest stretch with a period p <= 48
// (number of consecutive positions i with x[i] == x[i+p]) and the share of ones.
// Null model for random rows: common top/bottom about 1 bit (geometric), periodic stretch about log2(48 * width) < 20.
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> Row;
static const int NX[3][2]={{0,1},{0,2},{1,0}}, EM[3][2]={{0,1},{1,0},{0,1}};
static void tick(Row&x,Row&y){ int q=0; size_t m=0; y.resize(x.size()+3); for(size_t i=0;i<x.size();i++){int b=x[i]; y[m++]=EM[q][b]; q=NX[q][b];}
  while(q){ y[m++]=EM[q][0]; q=NX[q][0]; } while(m>0&&y[m-1]==0) m--; x.assign(y.begin()+1,y.begin()+m); }
int main(int c,char**a){ int KMAX=atoi(a[1]); int WMAX=atoi(a[2]); long TMAX=atol(a[3]);
  // self-test: the orbit of 11 from notes/11286-escape.md
  { Row x={1,1,0,1},y; long want[13]={16,24,36,54,17,25,37,55,74,111,158,221,299}; for(int t=0;t<13;t++){ tick(x,y); long v=0; for(size_t i=0;i<x.size();i++) v|=(long)x[i]<<i; if(v!=want[t]){ puts("SELF-TEST FAILED"); return 1; } } }
  for(int s=0;s<=KMAX;s++){ Row seed; string name; if(s==0){ seed={1,1,0,1}; name="11"; } else { seed.assign(s,0); seed.push_back(1); name="2^"+to_string(s); }
    Row x=seed,y; long t=0; int next=64; vector<pair<long,Row>> rec; bool cyc=false; size_t wmax=x.size();
    while(t<TMAX && (int)x.size()<WMAX){ tick(x,y); t++; wmax=max(wmax,x.size()); if(x==seed){cyc=true;break;} while((int)x.size()>=next){ rec.push_back({t,x}); next*=2; } }
    if(cyc){ printf("%-5s cycle of period %ld, largest width %zu\n",name.c_str(),t,wmax); continue; }
    printf("%-5s no return in %ld ticks, width %zu; first arrival ticks:",name.c_str(),t,x.size()); for(auto&r:rec) printf(" %zu@%ld",r.second.size(),r.first); puts("");
    for(size_t i=0;i<rec.size();i++){ Row&r=rec[i].second; int n=r.size(); int best=0,bp=0; double ones=0; for(int v:r) ones+=v;
      for(int p=1;p<=48;p++){ int run=0; for(int k=0;k+p<n;k++){ if(r[k]==r[k+p]){ if(++run>best){best=run;bp=p;} } else run=0; } }
      printf("      width %5d: ones %.3f, longest periodic stretch %d (period %d)",n,ones/n,best,bp);
      int mt=0,mb=0,jt=-1,jb=-1; for(size_t j=0;j<i;j++){ Row&u=rec[j].second; int m=min(u.size(),r.size()),lt=0,lb=0; while(lt<m&&u[u.size()-1-lt]==r[r.size()-1-lt]) lt++; while(lb<m&&u[lb]==r[lb]) lb++; if(lt>mt){mt=lt;jt=j;} if(lb>mb){mb=lb;jb=j;} }
      if(i) printf(" | longest common top with an earlier record %d bits (width %zu), common bottom %d bits (width %zu)",mt,rec[jt<0?0:jt].second.size(),mb,rec[jb<0?0:jb].second.size()); puts(""); } } }
