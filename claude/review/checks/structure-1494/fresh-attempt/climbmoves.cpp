// ./climbmoves T : how many patterns of T moves keep a start of 1494 at or above its width the whole time?  Exact for all widths.
// Starts of T or more digits: every word of T states that can enter the top digit, by closure. Scan t starts at place t-1 in state A,
// so the words entering place T-1 are built place by place; from there on every place acts on the whole word.
// Starts of fewer than T digits: all of them, one by one.
#include <cstdio>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <thread>
using namespace std; typedef uint64_t u64;
static const int NX[3][2]={{0,1},{2,0},{0,0}}, OU[3][2]={{0,1},{1,0},{1,0}};
static u64 TR[3][65536];
inline u64 cell(int b,u64 w,int T){ u64 r=0; for(int i=0;i<T;i++){ int s=(w>>(2*i))&3; r|=(u64)NX[s][b]<<(2*i); b=OU[s][b]; } return r; }
inline u64 scan(u64 x,int s){ u64 y=0; for(int k=0;k<64;k+=16){ u64 t=TR[s][(x>>k)&65535]; y|=(t&65535)<<k; s=t>>16; } return y; }
static void uniq(vector<u64>&a){ sort(a.begin(),a.end()); a.erase(unique(a.begin(),a.end()),a.end()); }
int main(int c,char**v){ int T=atoi(v[1]); const int nt=4;
 for(int s=0;s<3;s++)for(int x=0;x<65536;x++){int q=s;u64 y=0;for(int i=0;i<16;i++){int d=x>>i&1;y|=(u64)OU[q][d]<<i;q=NX[q][d];}TR[s][x]=y|((u64)q<<16);}
 vector<u64> lst{0}; for(int j=0;j<T-1;j++){ vector<u64> n; for(u64 w:lst) for(int b=0;b<2;b++) n.push_back(cell(b,w,j+1)); uniq(n); lst.swap(n); }
 size_t cap=1<<16; while(cap<4*lst.size()) cap*=2; vector<u64> tab(cap,~0ull);
 auto ins=[&](u64 x){ size_t h=(x*0x9E3779B97F4A7C15ull)>>18; h&=cap-1; while(tab[h]!=~0ull){ if(tab[h]==x) return false; h=(h+1)&(cap-1);} tab[h]=x; return true; };
 for(u64 w:lst) ins(w);
 for(size_t i=0;i<lst.size();i++) for(int b=0;b<2;b++){ u64 y=cell(b,lst[i],T); if(lst.size()*2>cap){ cap*=2; tab.assign(cap,~0ull); for(u64 z:lst) ins(z);} if(ins(y)) lst.push_back(y); }
 size_t ns=lst.size(); vector<u64>().swap(tab);
 vector<vector<u64>> A(nt),S(nt); vector<thread> th;
 for(int k=0;k<nt;k++) th.emplace_back([&,k]{
   for(size_t i=k;i<ns;i+=nt){ u64 w=lst[i],m=0,r=0,d=1; int top=-1; bool ok=true; // d = the top digit, r = the digits above it
     for(int t=0;t<T&&ok;t++){ int s=(w>>(2*t))&3; u64 o=OU[s][d]; r=scan(r,NX[s][d]); d=o; int q=r?63-__builtin_clzll(r):(d?-1:-9); if(q>top) m|=1ull<<t; top=q; ok=top>=t; }
     if(ok) A[k].push_back(m); }
   for(u64 x=1+k;x<(1ull<<(T-1));x+=nt){ u64 y=x,m=0; int w0=64-__builtin_clzll(x),w=w0; bool ok=true;
     for(int t=0;t<T;t++){ y=scan(y,0)>>1; int q=y?64-__builtin_clzll(y):0; if(q<w0){ok=false;break;} if(q>w) m|=1ull<<t; w=q; } if(ok) S[k].push_back(m); }
   uniq(A[k]); uniq(S[k]); });
 for(auto&t:th)t.join(); vector<u64> a,s; for(int k=0;k<nt;k++){a.insert(a.end(),A[k].begin(),A[k].end()); s.insert(s.end(),S[k].begin(),S[k].end());} uniq(a); uniq(s);
 vector<u64> u=a; u.insert(u.end(),s.begin(),s.end()); uniq(u);
 printf("T %2d  words of states %8zu  patterns: starts of >= T digits %5zu, shorter starts %5zu, together %5zu\n",T,ns,a.size(),s.size(),u.size()); }
