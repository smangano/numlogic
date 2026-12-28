// Cheapest chain for the weak test at depth k (board, 27 Dec about 18:20 UTC).
// A stage-k word is the label word w of a path of R (y -> scan(b,y)//2, label 2*(y%2)+b) from 0 to its FIRST row >= 2^k. A reader that passes depth k
// accepts such a w; its states after the prefixes w[:i] properly colour the cut graph of w: cuts i < j conflict when w[:i]+w[j:] or w[:j]+w[i:]
// fails the depth-k filter. So live states >= min over w of the clique number. Conflicts only appear as w grows, so a depth-first search over paths
// prunes a prefix as soon as its clique number reaches the best complete word found. Waits between records are capped at D ticks and the word at LMAX.
// Usage: cheapest filter_k.txt k D LMAX seconds [bound: only words with clique below it are sought; "least clique" then prints the bound if none exists]    (filter file: n dead, then n rows of 4 next states; start state 0)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long L; typedef bitset<400> B;
static int NS,DEAD,K,D,LMAX; static vector<array<int,4>> T; static double TL; static clock_t t0;
static inline L G(int q,L y){ L o=0; int i=0; while(y||q){ int b=(int)(y&1); y>>=1; int e=q?!b:b; o|=(L)e<<i++; q=e?(q+1)%3:0; } return o>>1; }
static int W(L x){ return x?64-__builtin_clzll(x):0; }
struct Fr{ vector<int> sA,sB; vector<int> P; vector<B> adj; int cq=0; };   // sA[i*M+j] = run(P[i], w[j:]), sB[i*M+j] = run(P[j], w[i:]) for i<j
static const int M=400; static vector<Fr> st; static int w[M]; static int best=1e9; static vector<int> bestw; static long nodes=0, done=0; static bool timeout_=false;
static int cl, target=1<<30, nv=400;   // nv: number of cuts in the current graph
// Exact clique search with a colouring bound (Tomita and Seki style): colour the candidate set greedily; a vertex of colour c can extend the
// current clique by at most c more vertices, so candidates are tried from the last colour class down and the branch stops when size + c <= cl.
static void bk(B P,int size,const vector<B>&adj){ if(cl>=target) return; if(P.none()){ if(size>cl) cl=size; return; }
  int ord[400], col[400], m=0, c=0; B left=P;
  while(left.any()){ c++; B avail=left; for(int v=0;v<nv;v++) if(avail[v]){ ord[m]=v; col[m++]=c; left[v]=0; avail&=~adj[v]; } }
  for(int t=m-1;t>=0;t--){ if(size+col[t]<=cl||cl>=target) return; int v=ord[t]; bk(P&adj[v],size+1,adj); P[v]=0; } }
// lo: a known lower bound (the parent prefix's clique number: conflicts are never removed when a label is appended); stop: stop as soon as a clique of that size is found
static int clique(const vector<B>&adj,int n,int lo=0,int stop=1<<30){ cl=lo; target=stop; nv=n+1; B P; for(int i=0;i<=n;i++) P[i]=1; bk(P,0,adj); return cl; }
// Greedy colouring of the conflict graph on cuts 0..n: the number of colour classes is an upper bound on the clique number,
// so when it is below the bound no exact clique search is needed at this node.
static int greedy(const vector<B>&adj,int n){ B left; for(int i=0;i<=n;i++) left[i]=1; int c=0; while(left.any()){ c++; B avail=left; for(int v=0;v<=n;v++) if(avail[v]){ left[v]=0; avail&=~adj[v]; avail[v]=0; } } return c; }
static void dfs(int n,L y,int wait,int width){  // word length n, frame st[n]
  if(timeout_) return; if((++nodes&1023)==0 && (double)(clock()-t0)/CLOCKS_PER_SEC>TL){ timeout_=true; return; }
  Fr&f=st[n];
  if(W(y)>K){ int c=clique(f.adj,n,n>=1?st[n-1].cq:0); done++; if(c<best){ if(!getenv("ALLW")) best=c; bestw.assign(w,w+n); if(getenv("ALLW")){ printf("W "); for(int i=0;i<n;i++) printf("%d",w[i]); puts(""); } printf("  word of length %d with clique %d (ends at %llu)\n",n,c,y); fflush(stdout);} return; }
  if(n>=LMAX||wait>=D) return;
  f.cq=n>=1?st[n-1].cq:0; if(n>=2 && greedy(f.adj,n)>=best){ f.cq=clique(f.adj,n,f.cq,best); if(f.cq>=best) return; }
  for(int b=0;b<2;b++){ L z=G(b,y); int a=2*(int)(y&1)+b; if(n==0&&z==0) continue;   // never sit at or return to row 0: such words contain a shorter stage word as a suffix
    Fr&g=st[n+1]; w[n]=a; g.P=f.P; g.P.push_back(T[f.P[n]][a]); if(g.P[n+1]==DEAD) continue; g.adj.assign(M,B());
    for(int i=0;i<=n;i++) for(int j=i+1;j<=n;j++){ int x=T[f.sA[i*M+j]][a], u=T[f.sB[i*M+j]][a]; g.sA[i*M+j]=x; g.sB[i*M+j]=u; if(x==DEAD||u==DEAD){ g.adj[i][j]=1; g.adj[j][i]=1; } }
    for(int i=0;i<=n;i++){ int x=g.P[i]; int u=g.P[n+1]; for(int p=i;p<=n;p++) u=T[u][w[p]]; g.sA[i*M+n+1]=x; g.sB[i*M+n+1]=u; if(u==DEAD){ g.adj[i][n+1]=1; g.adj[n+1][i]=1; } }
    int nw=W(z)>width?0:wait+1; dfs(n+1,z,nw,max(width,W(z))); if(timeout_) return; } }
int main(int c,char**a){ FILE*F=fopen(a[1],"r"); if(fscanf(F,"%d %d",&NS,&DEAD)!=2) return 1; T.resize(NS); for(auto&r:T) for(int&x:r) if(fscanf(F,"%d",&x)!=1) return 1;
  K=atoi(a[2]); D=atoi(a[3]); LMAX=atoi(a[4]); if(LMAX>M-2){ fprintf(stderr,"LMAX %d too large: at most %d labels\n",LMAX,M-2); return 2; } TL=atof(a[5]); if(c>6) best=atoi(a[6]); st.resize(M+1); for(auto&f:st){ f.sA.assign(M*M,0); f.sB.assign(M*M,0); f.adj.assign(M,B()); } st[0].P={0}; t0=clock();
  dfs(0,0,0,0); printf("depth %d waits<=%d length<=%d: least clique %d, %s, nodes %ld, complete words %ld, word ",K,D,LMAX,best,timeout_?"TIME LIMIT (upper bound only)":"search complete",nodes,done); for(int x:bestw) printf("%d",x); puts(""); }
