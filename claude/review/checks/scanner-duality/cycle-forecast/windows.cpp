// Exact tree of cyclic rows above zero for 1494, one representative per rotation of the top row. p<=32.
// For windows of K rows: S_m = sum over nodes b of (descendants of b exactly K rows down / 2^p)^m, summed over blocks of K rows.
#include <bits/stdc++.h>
using namespace std; typedef uint32_t W; typedef uint64_t L;
int main(int c,char**a){ int p=atoi(a[1]); int show=c>2?atoi(a[2]):0; L m=(p==32)?0xffffffffull:((1ull<<p)-1); const double two=pow(2,p);
  auto rot=[&](L x,int g){return g?(((x>>g)|(x<<(p-g)))&m):x;};
  struct N{W u,v;}; vector<N> P,Q; vector<uint8_t> wp,wq; 
  const int J=5; int KK[J]={8,12,16,20,24}; vector<int> idp[J],idq[J]; vector<uint8_t> rw[J]; double Z[J][5]={}; vector<array<double,5>> LV;
  // level 1: u without two adjacent ones, v=0
  for(L x=1;x<=m;x++){ if(x&rot(x,1)) continue; bool rep=true; int orb=p; for(int g=1;g<p;g++){ L y=rot(x,g); if(y<x){rep=false;break;} if(y==x){orb=g;break;} } if(rep){P.push_back({(W)x,0});wp.push_back(orb);} }
  for(int j=0;j<J;j++){ idp[j].resize(P.size()); iota(idp[j].begin(),idp[j].end(),0); rw[j]=wp; }
  double T=1,G=0,hit=0; int d=1; size_t big=0; vector<double> lev;
  auto acc=[&](){ double S=0; for(size_t i=0;i<P.size();i++){ S+=wp[i]; if(rot(P[i].u,1)==P[i].v && !(p%2==0&&rot(P[i].u,p/2)==P[i].u)) hit+=wp[i]; } T+=S; lev.push_back(S/two); big=max(big,P.size()); };
  acc();
  for(d=2;;d++){ Q.clear(); wq.clear(); for(int j=0;j<J;j++) idq[j].clear();
    for(size_t i=0;i<P.size();i++){ L u=P[i].u,s=rot(u,1)^P[i].v; L one=rot(s,p-1),need=one|(s&~u),zero=rot(~s&m&u,p-1); if(need&zero) continue; L nn=~s&~u&m; if(nn&need&rot(need,1)) continue;
      L fr=m&~need&~zero; fr&=~(nn&rot(need,1)); fr&=~rot(nn&need,p-1); size_t b=Q.size();
      // enumerate subsets by iterative doubling
      Q.push_back({(W)need,(W)u}); for(L x=fr;x;x&=x-1){ int t=__builtin_ctzll(x),pr=(t+p-1)%p,ne=(t+1)%p; size_t e=Q.size(); for(size_t k=b;k<e;k++){ L w=Q[k].u; if(((nn>>pr&1)&&(w>>pr&1))||((nn>>t&1)&&(w>>ne&1))) continue; Q.push_back({(W)(w|(1ull<<t)),(W)u}); } }
      size_t e=Q.size(); wq.resize(e,wp[i]); for(int j=0;j<J;j++) idq[j].resize(e,idp[j][i]); }
    if(Q.empty()) break; P.swap(Q); wp.swap(wq); for(int j=0;j<J;j++) idp[j].swap(idq[j]); acc();
    for(int j=0;j<J;j++) if((d-1)%KK[j]==0){ vector<L> ct(rw[j].size(),0); for(int z:idp[j]) ct[z]++; for(size_t b=0;b<ct.size();b++) if(ct[b]){ double f=ct[b]/two,w=rw[j][b]; for(int q=0;q<4;q++) Z[j][q]+=KK[j]*w*pow(f,1<<q); }
        iota(idp[j].begin(),idp[j].end(),0); if(idp[j].size()!=P.size()) {idp[j].resize(P.size()); iota(idp[j].begin(),idp[j].end(),0);} rw[j]=wp; }
    if(show&&d%show==0){ printf("  level %d per 2^p %.4g\n",d,lev.back()); fflush(stdout);} }
  printf("lap %d: levels %d, T/2^p %.5g, expected cycles %.4g; true new points %.0f (cycles %.0f); largest level %zu\n",p,d-1,T/two,T/two/p,hit,hit/p,big);
  for(int j=0;j<J;j++) printf("   window %2d rows: laps 1 %.4g, 2 %.4g (cycles %.3g), 4 %.4g (cycles %.3g), 8 %.4g (cycles %.3g)\n",KK[j],Z[j][0],Z[j][1],Z[j][1]/2/p,Z[j][2],Z[j][2]/4/p,Z[j][3],Z[j][3]/8/p);
}
