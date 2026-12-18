/* Lower bound on the read-once width of any descent certificate.

   Fix a machine F, a width N and a deadline tau.  Put LIM = 2^(N-1).
     A_j = states F^j(x), x of width N, with F^t(x) >= LIM for all t <= j   (alive, reachable)
     S_i = states y with F^t(y) >= LIM for all t <= i                         (survive i more ticks)
   A certificate P_tau, ..., P_0 must have A_j inside P_{tau-j} and P_i disjoint from S_i.
   A synchronous automaton reading y from the low wire (with any unary tracks for N and i)
   has, after l wires, the same state on two prefixes u, u' only if no suffix z has
   u.z in A_j and u'.z in S_{tau-j}.  So a clique of pairwise incompatible prefixes of
   length l is a lower bound on the number of states.  This program finds cliques greedily.

   usage: ./sepwidth MACHINE N SLACK_NUM SLACK_ADD LMAX
     MACHINE: T G U C(copy-flip 1494)
     deadline = exact worst case tau(N) * SLACK_NUM + SLACK_ADD
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
static char M;
static inline int wid(u128 x){ u64 hi=(u64)(x>>64); if(hi) return 128-__builtin_clzll(hi); u64 lo=(u64)x; return lo?64-__builtin_clzll(lo):0; }
static u128 cf(u128 x){
  int n=wid(x); int pp=0,pc=0,xp=0; u128 y=0;
  for(int i=0;i<n+2;i++){ int xi=(int)((x>>i)&1);
    int nx = i>=1 ? ((xi&(1-pc)) | ((1-xi)&xp&(1-pp))) : xi;
    y |= (u128)((int)((x>>(i+1))&1)^nx) << i; pp=pc; pc=nx; xp=xi; }
  return y; }
static inline u128 F(u128 x){
  switch(M){
    case 'T': return (x&1)? (3*x+1)>>1 : x>>1;
    case 'G': return (x&1)? x^(x>>1) : x>>1;
    case 'U': return (x&1)? (x>>1)^((x&~(x>>1))<<1) : x>>1;
    default:  return cf(x);
  } }
/* edge store per prefix length */
static int LMAX; static u64 **adj[20]; /* adj[l][u] bitset over 2^l */
static void addedge(int l,u64 u,u64 v){ adj[l][u][v>>6]|=1ULL<<(v&63); adj[l][v][u>>6]|=1ULL<<(u&63); }
static int clique(int l){
  int n=1<<l, words=(n+63)/64, best=0; int *deg=malloc(n*sizeof(int)); int *ord=malloc(n*sizeof(int));
  for(int u=0;u<n;u++){ int d=0; for(int w=0;w<words;w++) d+=__builtin_popcountll(adj[l][u][w]); deg[u]=d; }
  u64 *cand=malloc(words*8);
  for(int rep=0;rep<200;rep++){
    /* random start among vertices with positive degree, then greedily add the candidate of largest degree (ties random) */
    int s=-1; for(int tries=0;tries<50;tries++){ int u=rand()%n; if(deg[u]>0){s=u;break;} }
    if(s<0) break;
    memcpy(cand,adj[l][s],words*8); int size=1;
    for(;;){ int bu=-1,bd=-1;
      for(int w=0;w<words;w++){ u64 b=cand[w]; while(b){ int u=w*64+__builtin_ctzll(b); b&=b-1;
          int d=0; for(int q=0;q<words;q++) d+=__builtin_popcountll(adj[l][u][q]&cand[q]);
          d=d*4+(rand()&3); if(d>bd){bd=d;bu=u;} } }
      if(bu<0) break; size++;
      for(int w=0;w<words;w++) cand[w]&=adj[l][bu][w]; }
    if(size>best) best=size; }
  free(deg);free(ord);free(cand); return best; }
/* greedy colouring: an upper bound on the chromatic number of the incompatibility graph at one level */
static int colouring(int l){
  int n=1<<l, words=(n+63)/64; int *col=malloc(n*sizeof(int)); int *deg=malloc(n*sizeof(int)); int used=0;
  for(int u=0;u<n;u++){ col[u]=-1; int d=0; for(int w=0;w<words;w++) d+=__builtin_popcountll(adj[l][u][w]); deg[u]=d; }
  for(;;){ int bu=-1,bd=0; for(int u=0;u<n;u++) if(col[u]<0 && deg[u]>bd){bd=deg[u];bu=u;}
    if(bu<0) break; char seen[4096]; memset(seen,0,sizeof seen);
    for(int w=0;w<words;w++){ u64 b=adj[l][bu][w]; while(b){ int v=w*64+__builtin_ctzll(b); b&=b-1; if(col[v]>=0) seen[col[v]]=1; } }
    int c=0; while(seen[c]) c++; col[bu]=c; if(c+1>used) used=c+1; }
  free(col);free(deg); return used?used:1; }
int main(int argc,char**argv){
  M=argv[1][0]; int N=atoi(argv[2]); int snum=atoi(argv[3]), sadd=atoi(argv[4]); LMAX=atoi(argv[5]);
  u128 LIM=(u128)1<<(N-1);
  /* exact tau */
  int tau=0; u64 never=0;
  for(u64 x=LIM;x<2*(u64)LIM;x++){ u128 y=x; int t=0; while(y>=LIM && t<100000){ y=F(y); t++; } if(t>=100000){never++;continue;} if(t>tau) tau=t; }
  int dl=tau*snum+sadd;
  printf("machine %c N %d exact_tau %d never %llu deadline %d\n",M,N,tau,(unsigned long long)never,dl);
  if(never){ printf("descent fails at this width; no certificate exists\n"); return 0; }
  int overall=0, oj=0, ol=0, chi=0;
  for(int l=1;l<=LMAX;l++){ int n=1<<l, words=(n+63)/64; adj[l]=malloc(n*sizeof(u64*)); for(int u=0;u<n;u++) adj[l][u]=calloc(words,8); }
  /* trajectories: for each j collect A_j on the fly */
  int *bestj=calloc(dl+2,sizeof(int));
  for(int j=1;j<dl;j++){
    for(int l=1;l<=LMAX;l++){ int n=1<<l, words=(n+63)/64; for(int u=0;u<n;u++) memset(adj[l][u],0,words*8); }
    long cnt=0; int i=dl-j;
    for(u64 x=LIM;x<2*(u64)LIM;x++){
      u128 a=x; int t=0; while(t<j && a>=LIM){ a=F(a); t++; }
      if(a<LIM) continue; cnt++;
      int W=wid(a);
      for(int l=1;l<=LMAX && l<W;l++){ u64 u=(u64)(a&(((u128)1<<l)-1)); u128 z=(a>>l)<<l;
        for(u64 v=0;v<(1ULL<<l);v++){ if(v==u) continue; if(adj[l][u][v>>6]>>(v&63)&1) continue;
          u128 y=z|v; int s=0; while(s<i && y>=LIM){ y=F(y); s++; if(y<LIM) break; }
          if(y>=LIM) addedge(l,u,v); } } }
    if(cnt==0) break;
    int bj=1, bl=0; for(int l=1;l<=LMAX;l++){ int c=clique(l); if(c>bj){bj=c;bl=l;} int g=colouring(l); if(g>chi) chi=g; }
    bestj[j]=bj; if(bj>overall){overall=bj;oj=j;ol=bl;}
  }
  printf("clique by time j:"); for(int j=1;j<dl;j++) if(bestj[j]>1) printf(" %d:%d",j,bestj[j]); printf("\n");
  printf("RESULT %c N %d deadline %d states_needed>= %d (time %d, prefix length %d); largest greedy colouring of one level %d\n",M,N,dl,overall,oj,ol,chi);
  return 0; }
