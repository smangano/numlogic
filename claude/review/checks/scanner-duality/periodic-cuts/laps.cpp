// Lap survival under a fixed boundary (from fertile.cpp). Per height, stderr prints a line "SI h starts endpoints
// starts-that-are-endpoints fixed-points" and then: height, live vertices, live phase-0 blocks, survivors of
// 1..12 laps of the exact map with every step live (endpoints deduplicated). 64-bit blocks: heights <= 63.
// Usage: laps H cap D < cycles.txt 2> counts.txt   (cuts d < D; the last block is cut D-1)
// Continuations of a 1494 cycle below a cut, for every period at once, one height at a time.
// Input lines: period p, width, then for every phase t the row (bits low first) as a 0/1 string.
// For a cut d the high part is fixed: s(t) is the state entering bit d, b(t) the bit emitted there.
// Vertices (t, v): v = the h bits below the cut; entering state free, leaving state s(t).
// If no directed cycle is left at height h, nothing of any period has h or more bits below the cut.
// Vertices at height h+1 lie over vertices at height h, so the sets stay small enough to go deep.
// At every height the map with entering state A is followed exactly: its cycles are integers.
// Those with more than p ticks are printed as [d, h, period, bits of v at phase 0].
// Usage: fertile H cap D < cycles.txt      (cuts d < D; a cut stops at cap vertices)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int NX[3][2]={{0,1},{2,0},{0,0}}, OT[3][2]={{0,1},{1,0},{1,0}};   // 1494
int main(int c,char**a){
  int H=atoi(a[1]); bool all=c>4;   // a fourth argument also prints other cycles of the same period
  size_t cap=c>2?atol(a[2]):400000; int p,W; int id=0;
  while(cin>>p>>W){
    vector<string> r(p); for(auto&x:r)cin>>x; id++;
    printf("cycle %d period %d width %d:",id,p,W); string open; int maxd=0; long exact=0; map<int,int> hist;
    vector<int> s(p,0);
    int D=c>3?atoi(a[3]):W; for(int d=0;d<W&&d<D;d++){
      // s = states entering bit d
      vector<int> b(p); for(int t=0;t<p;t++) b[t]=OT[s[t]][r[t][d]-'0'];
      vector<vector<u64>> A(p,vector<u64>(1,0)); int dead=0; bool over=false; string st;
      for(int h=1;h<=H;h++){
        vector<vector<u64>> B(p); 
        for(int t=0;t<p;t++){ for(u64 v:A[t]) for(int l=0;l<2;l++) B[t].push_back(v<<1|l); sort(B[t].begin(),B[t].end()); }
        vector<size_t> off(p+1,0); for(int t=0;t<p;t++) off[t+1]=off[t]+B[t].size(); size_t n=off[p];
        vector<array<int,3>> E(n); vector<int> outd(n,0),ind(n,0); vector<vector<int>> R(n);
        vector<int> ex(n,-1);
        for(int t=0;t<p;t++) for(size_t i=0;i<B[t].size();i++){ size_t k=off[t]+i; E[k]={-1,-1,-1};
          for(int q0=0;q0<3;q0++){ int q=q0; u64 o=0; for(int j=0;j<h;j++){int x=B[t][i]>>j&1; o|=(u64)OT[q][x]<<j; q=NX[q][x];}
            if(q!=s[t]) continue; u64 w=(o|(u64)b[t]<<h)>>1; int u=(t+1)%p; auto it=lower_bound(B[u].begin(),B[u].end(),w);
            if(it==B[u].end()||*it!=w) continue; int m=off[u]+(it-B[u].begin());
            if(q0==0) ex[k]=m;
            bool dup=false; for(int z=0;z<outd[k];z++) dup|=E[k][z]==m; if(!dup){E[k][outd[k]++]=m; ind[m]++; R[m].push_back(k);} } }
        // exact blocks of h bits: cycles of ex with length > p
        { vector<int> mark(n,0); for(size_t k=0;k<off[1];k++) if(!mark[k]){ int x=k,step=0; vector<int> path; while(x>=0&&!mark[x]){mark[x]=k+1; path.push_back(x); x=ex[x];}
            if(x>=0&&mark[x]==(int)k+1){ int a0=find(path.begin(),path.end(),x)-path.begin(), L=path.size()-a0; int k0=path[(a0+p-1)/p*p<(int)path.size()?(a0+p-1)/p*p:0]; { u64 own=0; if(L==p) for(int z=0;z<h&&z<d;z++) own|=(u64)(r[0][d-1-z]-'0')<<(h-1-z); if(L==p&&(!all||(h==d&&own==B[0][k0]))) continue; exact++; printf(" [%d,%d,%d,%llx]",d,h,L,(unsigned long long)B[0][k0]);} } } }
        // prune to vertices with infinite past and future
        vector<char> live(n,1); vector<int> q; vector<int> od=outd,id2=ind; for(size_t k=0;k<n;k++) if(!od[k]||!id2[k]){live[k]=0;q.push_back(k);}
        while(q.size()){ int k=q.back(); q.pop_back(); for(int z=0;z<outd[k];z++){int m=E[k][z]; if(live[m]&&--id2[m]==0){live[m]=0;q.push_back(m);}} for(int m:R[k]) if(live[m]&&--od[m]==0){live[m]=0;q.push_back(m);} }
        size_t alive=0; for(size_t k=0;k<n;k++) alive+=live[k]; { // lap survival of the exact A-map from live phase-0 vertices
  vector<long> surv; vector<int> cur; for(size_t k=0;k<off[1];k++) if(live[k]) cur.push_back(k);
  surv.push_back(cur.size());
  { vector<int> S,I; for(int k:cur){ int x=k; bool ok=true; for(int t=0;t<p;t++){ x=ex[x]; if(x<0||!live[x]){ok=false;break;} } if(ok){S.push_back(k); I.push_back(x);} }
    sort(I.begin(),I.end()); I.erase(unique(I.begin(),I.end()),I.end()); long both=0; for(int k:S) both+=binary_search(I.begin(),I.end(),k);
    long fixed=0; for(int k:S){ int x=k; for(int t=0;t<p;t++) x=ex[x]; fixed+=(x==k);} 
    fprintf(stderr,"SI %d %zu %zu %ld %ld\n",h,S.size(),I.size(),both,fixed); }
  for(int m=1;m<=12;m++){ vector<int> nx; for(int k:cur){ int x=k; bool ok=true; for(int t=0;t<p;t++){ x=ex[x]; if(x<0||!live[x]){ok=false;break;} } if(ok) nx.push_back(x);} sort(nx.begin(),nx.end()); nx.erase(unique(nx.begin(),nx.end()),nx.end()); cur=nx; surv.push_back(cur.size()); if(cur.empty())break; }
  fprintf(stderr,"%d %zu",h,alive); for(long v:surv) fprintf(stderr," %ld",v); fprintf(stderr,"\n"); }
        for(int t=0;t<p;t++){ vector<u64> C; for(size_t i=0;i<B[t].size();i++) if(live[off[t]+i]) C.push_back(B[t][i]); A[t]=C; }
        if(!alive){dead=h; break;}
        if(alive>cap){over=true; dead=h; break;}
      }
      if(!dead||over){ size_t m=0; for(auto&x:A)m+=x.size(); open+=" "+to_string(d)+(over?"(cap at "+to_string(dead)+")":"("+to_string(m)+")"); hist[99]++; } else { hist[dead]++; maxd=max(maxd,dead);} 
      for(int t=0;t<p;t++) s[t]=NX[s[t]][r[t][d]-'0'];
    }
    printf(" closed cuts %d, largest height needed %d | still open:%s\n",min(W,D)-hist[99],maxd,open.empty()?" none":open.c_str()); fflush(stdout);
  }
}
