// Pilot of the paired layer test with Codex's lag condition (PR 103).
// One table per height. Input: p, then p lines "block q" (block has >= k bits). Args: k L maxheight lag(0/1)
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
int P,L; const int NX[3][2]={{0,1},{2,0},{0,0}}, OUT[3][2]={{0,1},{1,0},{1,0}};
struct E{int ph; u32 a,b;}; // a = X*6+2q+top at current width
bool operator<(const E&x,const E&y){return tie(x.ph,x.a,x.b)<tie(y.ph,y.a,y.b);} bool operator==(const E&x,const E&y){return x.ph==y.ph&&x.a==y.a&&x.b==y.b;}
u32 headOf(int w,u32 s){ int top=s%2,q=s/2%3; u32 X=s/6,y=0; for(int i=0;i<w;i++){int b=X>>i&1; y|=OUT[q][b]<<i; q=NX[q][b];} return (y>>1)|(top<<(w-1)); }
vector<u32> headTab(int w){ vector<u32> h(6u<<w); for(u32 s=0;s<h.size();s++)h[s]=headOf(w,s); return h; }
void prune(int w,vector<E>&es,bool lag){
  auto hd=headTab(w); size_t N=(size_t)P<<(2*w); u32 S=6u<<w; int W=(S+63)/64;
  while(!es.empty()){
    size_t m=es.size(); vector<int> id(N,-1); int n=0; vector<u32> u(m),v(m);
    auto get=[&](int ph,u32 x,u32 y){ size_t k=((size_t)ph<<(2*w))|((size_t)x<<w)|y; if(id[k]<0)id[k]=n++; return (u32)id[k]; };
    for(size_t i=0;i<m;i++){auto&e=es[i]; u[i]=get(e.ph,e.a/6,e.b/6); v[i]=get((e.ph+1)%P,hd[e.a],hd[e.b]);}
    vector<u32> st(n+1); for(auto x:u)st[x+1]++; for(int i=0;i<n;i++)st[i+1]+=st[i]; vector<u32> to(m),pos(st.begin(),st.end()-1); for(size_t i=0;i<m;i++)to[pos[u[i]]++]=v[i];
    // Tarjan
    vector<int> low(n),num(n,-1),comp(n,-1); vector<u32> cur(st.begin(),st.end()-1); vector<int> stk,cs; int T=0,C=0;
    for(int s=0;s<n;s++) if(num[s]<0){ cs.push_back(s); num[s]=low[s]=T++; stk.push_back(s);
      while(!cs.empty()){int x=cs.back(); if(cur[x]<st[x+1]){int y=to[cur[x]++]; if(num[y]<0){num[y]=low[y]=T++;stk.push_back(y);cs.push_back(y);} else if(comp[y]<0)low[x]=min(low[x],num[y]);}
        else{cs.pop_back(); if(!cs.empty())low[cs.back()]=min(low[cs.back()],low[x]); if(low[x]==num[x]){int y;do{y=stk.back();stk.pop_back();comp[y]=C;}while(y!=x);C++;}}}}
    vector<E> k; vector<u32> ku,kv; for(size_t i=0;i<m;i++) if(comp[u[i]]==comp[v[i]]){k.push_back(es[i]);ku.push_back(u[i]);kv.push_back(v[i]);}
    if(!lag){es.swap(k);return;}
    vector<u64> F((size_t)n*W),G((size_t)n*W),X; 
    for(size_t i=0;i<k.size();i++){F[(size_t)ku[i]*W+k[i].a/64]|=1ull<<(k[i].a%64); G[(size_t)kv[i]*W+k[i].b/64]|=1ull<<(k[i].b%64);}
    for(int j=0;j<L-1;j++){ X.assign(F.size(),0); for(size_t i=0;i<k.size();i++){u64*d=&X[(size_t)ku[i]*W],*s=&F[(size_t)kv[i]*W];for(int z=0;z<W;z++)d[z]|=s[z];} F.swap(X);
      X.assign(G.size(),0); for(size_t i=0;i<k.size();i++){u64*d=&X[(size_t)kv[i]*W],*s=&G[(size_t)ku[i]*W];for(int z=0;z<W;z++)d[z]|=s[z];} G.swap(X);}
    vector<E> r; for(size_t i=0;i<k.size();i++) if((F[(size_t)kv[i]*W+k[i].b/64]>>(k[i].b%64)&1)&&(G[(size_t)ku[i]*W+k[i].a/64]>>(k[i].a%64)&1)) r.push_back(k[i]);
    bool same=r.size()==m; es.swap(r); if(same) return;
  }
}
int main(int c,char**v){ int k=atoi(v[1]); L=atoi(v[2]); int H=atoi(v[3]); bool lag=atoi(v[4]); cin>>P; vector<u64> bl(P); vector<int> q(P); for(int i=0;i<P;i++)cin>>bl[i]>>q[i];
  vector<E> S; auto hk=headTab(k),h1=headTab(k+1); u32 M=(1u<<k)-1;
  for(int t=0;t<P;t++){ u32 X=bl[t]&M,Y=bl[(t+1)%P]&M,s=X*6+2*q[t]+(Y>>(k-1)); if(hk[s]!=Y){puts("seed mismatch");return 1;} S.push_back({t,s,s}); }
  int full=0,last=-1; for(int h=0;h<=H;h++){
    vector<E> A; for(auto&e:S) if(e.a/2%3==0&&e.b/2%3==0)A.push_back(e); prune(k,A,lag); size_t bad=0; for(auto&e:A)bad+=e.a!=e.b;
    vector<set<u32>> n(P); size_t off=0; for(auto&e:S){n[e.ph].insert(e.a);off+=e.a!=e.b;} double pr=0; size_t sg=0; for(auto&x:n){pr+=(double)x.size()*x.size();sg+=x.size();}
    if(pr==(double)S.size()) full++; else {last=h;} if(bad) printf("full product at %d of %d layers, last incomplete layer %d\n",full,h+1,last); if(h%10==0||bad||S.empty()) printf("k%d L%d lag%d h%d single %zu pairs %zu offdiag %zu share_of_product %.3f bad %zu\n",k,L,lag,h,sg,S.size(),off,pr?S.size()/pr:0,bad),fflush(stdout);
    if(bad||S.empty()) return 0;
    vector<E> T; for(auto&e:S) for(int d1=0;d1<2;d1++)for(int r1=0;r1<3;r1++) if(NX[r1][d1]==(int)(e.a/2%3)) for(int d2=0;d2<2;d2++)for(int r2=0;r2<3;r2++) if(NX[r2][d2]==(int)(e.b/2%3)) T.push_back({e.ph,(2*(e.a/6)+d1)*6+2*r1+e.a%2,(2*(e.b/6)+d2)*6+2*r2+e.b%2});
    prune(k+1,T,lag); S.clear(); auto pj=[&](u32 s){return (s/6&M)*6+2*(s/2%3)+(h1[s]>>(k-1)&1);};
    for(auto&e:T)S.push_back({e.ph,pj(e.a),pj(e.b)}); sort(S.begin(),S.end()); S.erase(unique(S.begin(),S.end()),S.end());
  } }
