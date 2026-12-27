// 1494 with one free exchange. Independent check of the six-bit pair classification (PR 107), with the ceiling removed.
// For a cut k and a pair a < b of k-bit prefixes: start from every row reached from a seed below 2^N, close under the tick
// and under replacing the low k bits a by b and b by a. Report the widest row of the closure. The run of a pair stops when a
// row passes B bits or the closure holds more than CAP extra rows; then the pair is "open" and the width printed is a lower bound.
// Output lines: a b status(0 closed, 1 passed B bits, 2 row cap) widest rows_added.   Usage: relax N k B CAP [threads]
#include <bits/stdc++.h>
#include <thread>
using namespace std; typedef uint64_t L;
static inline L F(L x){ // B/C runs by the bit rule: q=0 reads b emits b; q=1 reads b emits !b; q=2 reads b emits !b then A
  L out=0; int q=0,i=0; while(x||q){ int b=x&1; x>>=1; int e=(q==0)?b:!b; out|=(L)e<<i++; q=e?(q+1)%3:0; } return out>>1; }
static int W(L x){ return x?64-__builtin_clzll(x):0; }
struct Set{ vector<L> t; size_t n=0,mask; Set(size_t b=1<<12):t(b,~0ull),mask(b-1){} static size_t h(L x){ x*=0x9e3779b97f4a7c15ull; return x^(x>>29);} bool has(L x)const{ for(size_t i=h(x)&mask;;i=(i+1)&mask){ if(t[i]==x) return true; if(t[i]==~0ull) return false; } }
  bool add(L x){ if(2*n>=t.size()){ vector<L> o; o.swap(t); t.assign(o.size()*2,~0ull); mask=t.size()-1; n=0; for(L y:o) if(y!=~0ull) add(y);} for(size_t i=h(x)&mask;;i=(i+1)&mask){ if(t[i]==x) return false; if(t[i]==~0ull){ t[i]=x; n++; return true; } } } };
int main(int c,char**a){ // cross-check of F against the base-six table
  for(L x=0;x<200000;x++){ L y=x,o=0; int q=0,i=0; while(y||q){ static int p6[6]={1,6,36,216,1296,7776}; int e=1494/p6[2*q+(y&1)]%6; y>>=1; o|=(L)(e&1)<<i++; q=e>>1; } if((o>>1)!=F(x)){ puts("scan mismatch"); return 1; } }
  int N=atoi(a[1]),k=atoi(a[2]),B=atoi(a[3]); size_t CAP=atoll(a[4]); int T=c>5?atoi(a[5]):4;
  Set R; int mw=0; for(L s=0;s<(1ull<<N);s++) for(L x=s;R.add(x);x=F(x)) mw=max(mw,W(x));
  L V=1ull<<k; vector<vector<L>> low(V); for(L x:R.t) if(x!=~0ull) low[x&(V-1)].push_back(x);
  fprintf(stderr,"N %d: %zu rows, widest %d\n",N,R.n,mw);
  vector<pair<L,L>> P; for(L x=0;x<V;x++) for(L y=x+1;y<V;y++) P.push_back({x,y}); vector<array<L,3>> res(P.size()); atomic<size_t> nx(0);
  auto job=[&]{ for(size_t i;(i=nx++)<P.size();){ auto[x,y]=P[i]; L d=x^y; Set S; vector<vector<L>> todo(B+1); int top=0; int w=mw,st=0; auto visit=[&](L z){ int v=W(z); w=max(w,v); if(v>B){ st=1; return; } if(!R.has(z)&&S.add(z)){ todo[v].push_back(z); top=max(top,v);} };
      for(L z:low[x]) visit(z^d); for(L z:low[y]) visit(z^d);
      while(!st){ if(S.n>CAP){ st=2; break; } while(top>0&&todo[top].empty()) top--; if(todo[top].empty()) break; L z=todo[top].back(); todo[top].pop_back(); visit(F(z)); L l=z&(V-1); if(l==x||l==y) visit(z^d); }
      res[i]={(L)st,(L)w,(L)S.n}; } };
  vector<thread> th; for(int i=0;i<T;i++) th.emplace_back(job); for(auto&t:th) t.join();
  for(size_t i=0;i<P.size();i++) printf("%llu %llu %llu %llu %llu\n",(unsigned long long)P[i].first,(unsigned long long)P[i].second,(unsigned long long)res[i][0],(unsigned long long)res[i][1],(unsigned long long)res[i][2]); }
