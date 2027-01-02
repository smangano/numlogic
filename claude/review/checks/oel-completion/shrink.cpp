// Greedy merging: shrink the 336-state reader for 14247 while the head sets stay finite (<= limit entries).
#define main old_main
#include "heads.cpp"
#undef main
#include <numeric>
int main(){int x=14247;for(int q=0;q<3;q++)for(int b=0;b<2;b++){int d=x%6;x/=6;nx[q][b]=d/2;ot[q][b]=d%2;}
 CAP=1<<12;TOT=6000;auto T=stack_reader(7,0);auto t0=chrono::steady_clock::now();mt19937 g(3);
 auto merge=[&](const vector<array<int,2>>&T,int a,int b){int n=T.size();vector<int>p(n);iota(p.begin(),p.end(),0);function<int(int)>f=[&](int i){return p[i]==i?i:p[i]=f(p[i]);};
   vector<array<int,2>> st={{a,b}};while(st.size()){auto e=st.back();st.pop_back();int u=f(e[0]),v=f(e[1]);if(u==v)continue;if(u>v)swap(u,v);p[v]=u;for(int c=0;c<2;c++)st.push_back({T[u][c],T[v][c]});}
   vector<int>id(n,-1);vector<int>ord={f(0)};id[f(0)]=0;vector<array<int,2>>R;for(size_t i=0;i<ord.size();i++){array<int,2>r;for(int c=0;c<2;c++){int w=f(T[ord[i]][c]);if(id[w]<0){id[w]=ord.size();ord.push_back(w);}r[c]=id[w];}R.push_back(r);}return R;};
 bool go=true;while(go&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()<45){go=false;int n=T.size();
   for(int k=0;k<n*(n-1)/2;k++){int a=g()%n,b=g()%n;if(a==b)continue;auto R=merge(T,a,b);if(solve(R).ok){T=R;go=true;break;}if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>50)break;}}
 Res r=solve(T);fprintf(stderr,"states %zu edges %zu heads %zu max %llu ok %d\n",T.size(),r.edges,r.heads,r.maxy,r.ok);printf("[");for(size_t i=0;i<T.size();i++)printf("%s[%d,%d]",i?",":"",T[i][0],T[i][1]);puts("]");}
