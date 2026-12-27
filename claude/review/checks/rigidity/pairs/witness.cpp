// One explicit path per pair: from a seed below 2^N, ticks of 1494 and exchanges of the k-bit prefixes a and b, to a row above B bits.
// Usage: witness N k B a1 b1 a2 b2 ...   Output: a b then the whole chain of rows. Checked by witness_check.py from the base-six table.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t L;
static inline L F(L x){ L out=0; int q=0,i=0; while(x||q){ int b=x&1; x>>=1; int e=(q==0)?b:!b; out|=(L)e<<i++; q=e?(q+1)%3:0; } return out>>1; }
static int W(L x){ return x?64-__builtin_clzll(x):0; }
int main(int c,char**a){ int N=atoi(a[1]),k=atoi(a[2]),B=atoi(a[3]); L V=1ull<<k; unordered_map<L,L> R; for(L s=0;s<(1ull<<N);s++){ L p=~0ull; for(L x=s;R.emplace(x,p).second;x=F(x)) p=x; }
  for(int j=4;j+1<c;j+=2){ L x=atoll(a[j]),y=atoll(a[j+1]),d=x^y; unordered_map<L,L> S; vector<vector<L>> q(B+1); int top=0; L end=0; auto visit=[&](L z,L p){ int w=W(z); if(w>B){ S[z]=p; end=z; return; } if(!R.count(z)&&S.emplace(z,p).second){ q[w].push_back(z); top=max(top,w);} };
    for(auto&r:R){ L l=r.first&(V-1); if(l==x||l==y) visit(r.first^d,r.first); }
    while(!end&&S.size()<6000000){ while(top>0&&q[top].empty()) top--; if(q[top].empty()) break; L z=q[top].back(); q[top].pop_back(); visit(F(z),z); L l=z&(V-1); if(!end&&(l==x||l==y)) visit(z^d,z); }
    if(!end){ printf("%llu %llu none\n",(unsigned long long)x,(unsigned long long)y); continue; }
    vector<L> ch; L z=end; for(;;){ ch.push_back(z); auto it=S.find(z); if(it!=S.end()) z=it->second; else { L p=R[z]; if(p==~0ull) break; z=p; } } reverse(ch.begin(),ch.end()); printf("%llu %llu",(unsigned long long)x,(unsigned long long)y); for(L r:ch) printf(" %llu",(unsigned long long)r); puts(""); } }
