// 1494: words of scanner states that a strip of d cells can emit at its top, for any contents and any states entering from below,
// optionally intersected with the gap rule (Lean: SmallMachine1494Gap). Deterministic automaton by subsets of contents; exact path counts
// w_L(s) in 128-bit integers; certificate rho = max_s w_{L+1}(s) / w_L(s), so that sum_a w_L(s_a) <= rho * w_L(s) at every state.
// Usage: stripd d gap(0/1) L
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u128; typedef vector<uint32_t> Set;
static const int NX[3][2]={{0,1},{2,0},{0,0}}, EM[3][2]={{0,1},{1,0},{1,0}};
struct H{ size_t operator()(const pair<Set,int>&p)const{ size_t h=p.second*1000003u+p.first.size(); for(uint32_t x:p.first) h=h*0x9E3779B97F4A7C15ull+x+(h>>29); return h; } };
int main(int c,char**a){ int d=atoi(a[1]),gap=atoi(a[2]),L=atoi(a[3]); uint32_t N=1u<<d;
  vector<uint32_t> nc(3*(size_t)N); vector<unsigned char> no(3*(size_t)N);
  for(uint32_t x=0;x<N;x++) for(int q0=0;q0<3;q0++){ int q=q0; uint32_t y=0; for(int i=0;i<d;i++){ int b=(x>>i)&1; y|=(uint32_t)EM[q][b]<<i; q=NX[q][b]; } nc[3*(size_t)x+q0]=y; no[3*(size_t)x+q0]=q; }
  unordered_map<pair<Set,int>,int,H> id; vector<const pair<Set,int>*> st; vector<array<int,3>> tr;
  Set all(N); iota(all.begin(),all.end(),0); auto add=[&](Set&&s,int g){ auto r=id.emplace(make_pair(move(s),g),(int)st.size()); if(r.second){ st.push_back(&r.first->first); tr.push_back({-1,-1,-1}); } return r.first->second; };
  add(move(all),3); vector<unsigned char> mark(N,0); size_t tot=0;
  for(size_t i=0;i<st.size();i++){ const Set S=st[i]->first; int g=st[i]->second; tot+=S.size(); // g: 3 = no mark yet, else ticks since the last mark mod 3 (0 means a multiple of 3)
    for(int o=0;o<3;o++){ int g2=g; if(gap){ if(o==0){ g2= g==3?3:(g+1)%3; } else { if(g!=3){ int dist=(g+1)%3; if(dist==0||(dist==1&&o!=1)||(dist==2&&o!=2)) continue; } g2=0; } } else g2=3;
      Set T; for(uint32_t x:S) for(int q=0;q<3;q++) if(no[3*(size_t)x+q]==o){ uint32_t y=nc[3*(size_t)x+q]; if(!mark[y]){mark[y]=1;T.push_back(y);} }
      for(uint32_t y:T) mark[y]=0; if(T.empty()) continue; sort(T.begin(),T.end()); tr[i][o]=add(move(T),g2); } }
  size_t n=st.size(); vector<u128> w(n,1),w2(n); long double worst=0; int arg=0;
  for(int l=0;l<=L;l++){ for(size_t i=0;i<n;i++){ u128 s=0; for(int o=0;o<3;o++) if(tr[i][o]>=0) s+=w[tr[i][o]]; w2[i]=s; }
    if(l==L){ for(size_t i=0;i<n;i++){ long double r=(long double)w2[i]/(long double)w[i]; if(r>worst){worst=r;arg=i;} } break; } w.swap(w2); }
  u128 mn=w[0]; for(auto v:w) mn=min(mn,v); // exact check of the certificate with rho = ceil(worst*10000)/10000 + 1e-4
  long R=(long)ceill(worst*10000)+1; bool ok=true; for(size_t i=0;i<n;i++) if(w2[i]*10000>(u128)R*w[i]) ok=false;
  printf("d %d gap %d: states %zu, sum of set sizes %zu, L %d: max ratio %.6Lf, exact check with rho = %ld/10000: %s, K = w(init)/min w = %.3Lf\n",d,gap,n,tot,L,worst,R,ok?"holds":"FAILS",(long double)w[0]/(long double)mn); }
