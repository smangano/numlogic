// Two-sided version: every position carries a suffix summary (as in fix2) and the states of the scanners of the next G ticks of x and y on the prefix.
#include <bits/stdc++.h>
using namespace std; typedef long long L; int nx[3][2],ot[3][2];
int M,C0,P,CAP,K,G; typedef vector<int> V; map<V,int> id; vector<V> st; bool over=false;
int get(const V&v){auto it=id.find(v);if(it!=id.end())return it->second;int n=st.size();id[v]=n;st.push_back(v);return n;}
unordered_map<L,int> dc;
V runs(const V&raw){V r;for(int a=raw.size()-1;a>=2;a--){int pr=raw[a];if(!r.empty()&&r[0]/64==pr){int c=r[0]%64+1;if(c>=C0+P)c=C0;r[0]=pr*64+c;}else r.insert(r.begin(),pr*64+1);}if((int)r.size()>M)r.resize(M);V v={2,0};v.insert(v.end(),r.begin(),r.end());return v;}
int dl(int s,int i,int j){L key=(L)s*4+2*i+j;auto it=dc.find(key);if(it!=dc.end())return it->second;V v=st[s];int a,pr=2*i+j;
 if(v.size()==2&&v[0]==0&&pr==0)a=s;
 else if(v[0]<2){if(j)v[0]=1;v.insert(v.begin()+2,pr);if(!v[0]){v[1]++;if(v[1]>CAP)over=true;}else{v[1]=0;if((int)v.size()-2>K)v=runs(v);}a=get(v);}
 else{if(v.size()>2&&v[2]/64==pr){int c=v[2]%64+1;if(c>=C0+P)c=C0;v[2]=pr*64+c;}else v.insert(v.begin()+2,pr*64+1);if((int)v.size()>2+M)v.resize(2+M);a=get(v);}
 dc[key]=a;return a;}
// g: for x and y, G levels, each 0=not started,1..3 = state+1
int pw[20];
int adv1(int g,int b,int&o){int r=0;o=-1;int d=b;for(int l=0;l<G;l++){int q=g/pw[l]%4;if(d<0){r+=q*pw[l];continue;}int s=q?q-1:0;int e=q?ot[s][d]:-1;r+=(nx[s][d]+1)*pw[l];if(l==0)o=e;d=e;}return r;}
int W;int adv(int g,int i,int j){int o;return adv1(g%W,i,o)+W*adv1(g/W,j,o);}
int main(int c,char**v){int k=atoi(v[1]),z=k;M=atoi(v[2]);C0=atoi(v[3]);P=atoi(v[4]);CAP=atoi(v[5]);int LIM=atoi(v[6]);K=atoi(v[7]);G=atoi(v[8]);pw[0]=1;for(int i=1;i<20;i++)pw[i]=i<15?pw[i-1]*4:0;W=pw[G];
 for(int q=0;q<3;q++)for(int b=0;b<2;b++){int d=z%6;z/=6;nx[q][b]=d/2;ot[q][b]=d%2;}
 char nm[99];sprintf(nm,"%d m=%d c0=%d p=%d K=%d G=%d",k,M,C0,P,K,G);
 int e=get({0,0});set<array<int,4>> E;vector<array<int,5>> EL; // (g,a,i,j,s2)
 auto add=[&](int g,int i,int j,int s2){int a=dl(s2,i,j);if(E.insert({g,s2,i,j}).second)EL.push_back({g,a,i,j,s2});return a;};
 set<int> I;
 {map<pair<int,int>,vector<array<int,3>>> out;vector<pair<int,int>> q={{e,0}};set<pair<int,int>> sn(q.begin(),q.end());
  for(size_t n=0;n<q.size();n++){auto[s,l]=q[n];I.insert(s);for(int b=0;b<2;b++){pair<int,int> t={dl(s,b,l),b};out[t].push_back({l,(int)s,l});if(sn.insert(t).second)q.push_back(t);}if(q.size()>100000||over){puts("init too big");return 1;}}
  set<array<int,3>> f;vector<array<int,3>> w;for(auto&t:sn){f.insert({t.first,t.second,0});w.push_back({t.first,t.second,0});}
  while(!w.empty()){auto t=w.back();w.pop_back();for(auto&o:out[{t[0],t[1]}]){add(t[2],t[1],o[0],o[1]);array<int,3> u={o[1],o[2],adv(t[2],t[1],o[0])};if(f.insert(u).second)w.push_back(u);}}}
 for(int round=0;round<600;round++){
  size_t e0=EL.size(),i0=I.size();unordered_map<L,vector<array<int,3>>> out;for(auto&a:EL)out[(L)a[1]*W*W+a[0]].push_back({a[2],a[3],a[4]});
  map<array<int,3>,int> nid;vector<array<int,3>> nd;vector<vector<array<int,3>>> pre;
  auto node=[&](int s,int g,int h){auto it=nid.find({s,g,h});if(it!=nid.end())return it->second;int n=nd.size();nid[{s,g,h}]=n;nd.push_back({s,g,h});pre.emplace_back();return n;};
  set<int> roots;for(int s:I){auto it=out.find((L)s*W*W);if(it==out.end())continue;for(auto&o:it->second)roots.insert(node(o[2],adv(0,o[0],o[1]),0));}
  for(size_t n=0;n<nd.size();n++){auto[s,g,h]=nd[n];auto it=out.find((L)s*W*W+g);if(it==out.end())continue;int p=g%4-1,r=g/W%4-1;for(auto&o:it->second){int a=ot[p][o[0]],b=ot[r][o[1]];int u=node(o[2],adv(g,o[0],o[1]),adv(h,a,b));pre[u].push_back({a,b,(int)n});}if((int)nd.size()>LIM*8){printf("%s: too many nodes at round %d\n",nm,round);return 1;}}
  vector<set<int>> T(nd.size());vector<pair<int,int>> w;
  for(size_t n=0;n<nd.size();n++)if(nd[n][0]==e){int g=nd[n][1],h=nd[n][2],p=g%4-1,r=g/W%4-1,a1=ot[p][0],b1=ot[r][0],a2=ot[nx[p][0]][0],b2=ot[nx[r][0]][0];int s=add(adv(h,a1,b1),a2,b2,e);int u=add(h,a1,b1,s);if(T[n].insert(u).second)w.push_back({(int)n,u});}
  while(!w.empty()&&!over){auto[t,u]=w.back();w.pop_back();for(auto&o:pre[t]){int a=add(nd[o[2]][2],o[0],o[1],u);if(T[o[2]].insert(a).second)w.push_back({o[2],a});}if((int)st.size()>LIM){printf("%s: over %d summaries at round %d\n",nm,LIM,round);return 1;}}
  if(over){printf("%s: excess over %d at round %d, %zu summaries\n",nm,CAP,round,st.size());return 1;}
  for(int t:roots)for(int u:T[t])I.insert(u);
  if(EL.size()==e0&&I.size()==i0){int big=0;for(auto&s:st)if(!s[0])big=max(big,s[1]);printf("%s: CLOSED round %d, %zu summaries, %zu edges, excess %d\n",nm,round,st.size(),EL.size(),big);
   if(c>9){FILE*f=fopen(v[9],"w");fprintf(f,"%d %zu %zu %d %d\n",k,EL.size(),I.size(),e,W);for(auto&a:EL)fprintf(f,"%d %d %d %d %d %d\n",a[1],a[0],a[2],a[3],a[4],adv(a[0],a[2],a[3]));for(int s:I)fprintf(f,"%d\n",s);fclose(f);}return 0;}
 }puts("rounds");}
