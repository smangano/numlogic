// What can the finite-head rule (drafts A and B) prove? For a reader of the low bits, compute the LEAST head sets
// closed under a tick. If every set is finite the certificate exists for that reader; otherwise this reader fails.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int nx[3][2],ot[3][2]; U CAP; size_t TOT;
U scan(int q,U y){U r=0;int s=0;while(y){int b=y&1;r|=(U)ot[q][b]<<s;q=nx[q][b];y>>=1;s++;}r|=(U)ot[q][0]<<s;r|=(U)ot[nx[q][0]][0]<<(s+1);return r;}
struct Res{bool ok;size_t edges,heads;U maxy;};
Res solve(const vector<array<int,2>>&T){
  int n=T.size(); vector<char> seen(n*3*n); vector<array<int,3>> E; vector<vector<array<int,2>>> by(n);
  auto add=[&](int a,int q,int b){size_t k=((size_t)a*3+q)*n+b; if(!seen[k]){seen[k]=1;E.push_back({a,q,b});by[a].push_back({q,b});}};
  for(int v=0;v<2;v++)add(T[0][v],nx[0][v],0);
  for(size_t i=0;i<E.size();i++){auto e=E[i];for(int v=0;v<2;v++)add(T[e[0]][v],nx[e[1]][v],T[e[2]][ot[e[1]][v]]);}
  vector<unordered_set<U>> H(n); vector<pair<int,U>> W; U m=0;
  auto put=[&](int a,U y){if(H[a].insert(y).second){W.push_back({a,y});m=max(m,y);}};
  for(int a=0;a<n;a++)put(a,0);
  for(size_t i=0;i<W.size();i++){auto w=W[i];if(w.second>CAP||W.size()>TOT)return{false,E.size(),W.size(),m};
    for(auto&e:by[w.first])put(T[e[1]][ot[e[0]][w.second&1]],scan(e[0],w.second)>>1);}
  return{true,E.size(),W.size()-n,m};}
// reader: states of the first m ticks plus the last j digits
vector<array<int,2>> stack_reader(int m,int j){map<vector<int>,int> id;vector<vector<int>> L;vector<array<int,2>> T;
  auto get=[&](vector<int> s){auto it=id.find(s);if(it!=id.end())return it->second;int k=L.size();id[s]=k;L.push_back(s);return k;};
  get(vector<int>{0});
  for(size_t i=0;i<L.size()&&L.size()<20000;i++){array<int,2> t;for(int b=0;b<2;b++){auto s=L[i];int last=s[0];vector<int> r={0};
     if(j){int k=last?last:1;k=2*k+b;if(k>=(2<<j))k=(k&((1<<j)-1))|(1<<j);r[0]=k;}
     int c=b;for(size_t u=1;u<s.size();u++){int q=s[u];r.push_back(nx[q][c]);c=ot[q][c];}
     if((int)s.size()-1<m)r.push_back(nx[0][c]); t[b]=get(r);}T.push_back(t);}
  if(T.size()!=L.size())T.clear();return T;}
int main(int c,char**v){int code=atoi(v[1]);int maxK=atoi(v[2]);int x=code;for(int q=0;q<3;q++)for(int b=0;b<2;b++){int d=x%6;x/=6;nx[q][b]=d/2;ot[q][b]=d%2;}
  string out=to_string(code)+":"; bool any=false; auto t0=chrono::steady_clock::now(); long tried=0;
  CAP=1<<12;TOT=3000;
  for(int K=1;K<=maxK&&!any;K++){ // canonical accessible readers in breadth-first numbering
    vector<array<int,2>> T(K,{0,0}); function<bool(int,int)> rec=[&](int p,int used)->bool{
      if(p==2*K){if(used!=K)return false;tried++;Res r=solve(T);if(r.ok){out+=" small reader K="+to_string(K)+" edges="+to_string(r.edges)+" heads="+to_string(r.heads)+" max="+to_string(r.maxy);out+=" T=";for(auto&t:T)out+=to_string(t[0])+to_string(t[1])+",";return true;}return false;}
      if(p/2>=used)return false;
      for(int t=0;t<min(used+1,K);t++){T[p/2][p%2]=t;if(rec(p+1,max(used,t+1)))return true;}return false;};
    any=rec(0,1);}
  CAP=1<<20;TOT=400000;
  if(!any)for(int s=1;s<=atoi(v[3])&&!any;s++)for(int m=0;m<=s&&!any;m++){int j=s-m;if(m>atoi(v[4])||j>10)continue;auto T=stack_reader(m,j);if(T.empty()||T.size()>12000)continue;tried++;Res r=solve(T);if(r.ok){any=true;out+=" stacked reader ticks="+to_string(m)+" digits="+to_string(j)+" states="+to_string(T.size())+" edges="+to_string(r.edges)+" heads="+to_string(r.heads)+" max="+to_string(r.maxy);}}
  if(!any)out+=" none";
  printf("%s | readers %ld | %.1fs\n",out.c_str(),tried,chrono::duration<double>(chrono::steady_clock::now()-t0).count());}
