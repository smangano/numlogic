// Lift tree of R (see lifttree.cpp), one parent at a time: S_j = rows at their first arrival at width j+1; children of y = rows at first arrival at
// width j+2 reached from y within D ticks while staying below that width. Per level: rows, share of parents without children, mean and largest
// number of children, share of the next level produced by the most fertile 1% of parents, mean number of parents per child, and the share of
// rows that still have a descendant LOOK levels later (exact while the level fits in CAP rows; above CAP a uniform sample of CAP rows is kept
// and the row count is scaled, so later counts are estimates). Usage: offspring D LEVELS CAP LOOK seed
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U; typedef uint64_t L;
static inline U G(int q,U y){ U o=0; int i=0; while(y||q){ int b=(int)(y&1); y>>=1; int e=q?!b:b; o|=(U)e<<i++; q=e?(q+1)%3:0; } return o>>1; }
static int W(U x){ L h=x>>64,l=x; return h?128-__builtin_clzll(h):l?64-__builtin_clzll(l):0; }
struct Hs{ size_t operator()(U x)const{ L z=((L)x^(L)(x>>64)*0xff51afd7ed558ccdull)*0x9e3779b97f4a7c15ull; return z^(z>>29);} };
typedef unordered_set<U,Hs> Set;
static void kids(U y,int w,int D,vector<U>&out){ Set cur{y},res; for(int t=0;t<D&&!cur.empty();t++){ Set nw; for(U x:cur) for(int q=0;q<2;q++){ U z=G(q,x); if(W(z)>w) res.insert(z); else nw.insert(z);} cur.swap(nw);} out.assign(res.begin(),res.end()); }
int main(int c,char**a){ int D=atoi(a[1]),K=atoi(a[2]); size_t CAP=atoll(a[3]); int LOOK=atoi(a[4]); mt19937_64 g(atoll(a[5])); vector<U> S{1}; double scale=1; vector<vector<U>> rowsAt; deque<vector<vector<int>>> hist; // child index lists per level
  printf("level rows(est) sampled childless mean max top1%%share parents/child alive_after_%d\n",LOOK); vector<double> est; vector<string> line;
  for(int j=0;j<K&&j<125;j++){ unordered_map<U,int,Hs> idx; vector<U> nx; vector<vector<int>> ch(S.size()); vector<int> cnt(S.size()); vector<U> k; size_t edges=0,zero=0,mx=0;
    for(size_t i=0;i<S.size();i++){ kids(S[i],j+1,D,k); cnt[i]=k.size(); edges+=k.size(); zero+=k.empty(); mx=max(mx,k.size()); for(U z:k){ auto it=idx.find(z); if(it==idx.end()){ it=idx.emplace(z,nx.size()).first; nx.push_back(z);} ch[i].push_back(it->second);} }
    // share of distinct children reachable from the most fertile 1% of parents
    vector<int> ord(S.size()); iota(ord.begin(),ord.end(),0); sort(ord.begin(),ord.end(),[&](int x,int y){return cnt[x]>cnt[y];}); size_t top=max<size_t>(1,S.size()/100); vector<char> got(nx.size(),0); size_t tg=0; for(size_t i=0;i<top;i++) for(int z:ch[ord[i]]) if(!got[z]){ got[z]=1; tg++; }
    char buf[300]; snprintf(buf,300,"%3d %.4g %zu %.3f %.2f %zu %.3f %.2f",j,scale*S.size(),S.size(),(double)zero/S.size(),(double)edges/S.size(),mx,nx.empty()?0.0:(double)tg/nx.size(),nx.empty()?0.0:(double)edges/nx.size()); line.push_back(buf);
    // survival LOOK levels back: mark rows of level j-LOOK+1.. that reach level j+1 (only through kept samples, so a lower bound once sampling starts)
    rowsAt.push_back(S); hist.push_back(ch); if((int)hist.size()>LOOK) hist.pop_front();
    if((int)hist.size()==LOOK){ vector<char> alive(nx.size(),1); for(int l=LOOK-1;l>=0;l--){ vector<char> al(hist[l].size(),0); for(size_t i=0;i<hist[l].size();i++) for(int z:hist[l][i]) if(z>=0&&alive[z]){ al[i]=1; break; } alive.swap(al); } size_t s=0; for(char x:alive) s+=x; char b2[40]; snprintf(b2,40," %.3f",(double)s/alive.size()); line[j-LOOK+1]+=b2; }
    if(nx.empty()){ line.push_back("extinct"); break; }
    if(nx.size()>CAP){ // keep a uniform sample; children indices of the kept history must be remapped (dropped children become -1)
      vector<int> perm(nx.size()); iota(perm.begin(),perm.end(),0); shuffle(perm.begin(),perm.end(),g); vector<int> mp(nx.size(),-1); vector<U> kept; for(size_t i=0;i<CAP;i++){ mp[perm[i]]=i; kept.push_back(nx[perm[i]]); }
      for(auto&v:hist.back()) for(int&z:v) z=mp[z]; scale*=(double)nx.size()/CAP; nx.swap(kept); }
    S.swap(nx); }
  if(LOOK>=K){ // reduced tree: rows of each level with a descendant in the last level computed
    vector<char> alive(hist.back().size(),0); for(size_t i=0;i<hist.back().size();i++) alive[i]=!hist.back()[i].empty(); vector<size_t> red(hist.size()); 
    for(int l=(int)hist.size()-1;l>=0;l--){ vector<char> al(hist[l].size(),0); if(l==(int)hist.size()-1) al=alive; else for(size_t i=0;i<hist[l].size();i++) for(int z:hist[l][i]) if(z>=0&&alive[z]){ al[i]=1; break; } size_t s=0; for(char x:al) s+=x; red[l]=s; if(c>6&&l==atoi(a[6])){ FILE*f=fopen("dump.txt","w"); for(size_t i=0;i<al.size();i++){ U y=rowsAt[l][i]; fprintf(f,"%d %016llx%016llx\n",(int)al[i],(unsigned long long)(y>>64),(unsigned long long)y); } fclose(f); } alive.swap(al); }
    for(size_t l=0;l<red.size();l++) line[l]+=" reduced "+to_string(red[l]); }
  for(auto&s:line) puts(s.c_str()); }
