// zoo.c - classify "drop-low-wire after an n-state Mealy scan" Boolean machines.
// A machine has states 0..n-1 (start 0). It scans the input wires from wire 0 up,
// emitting one output bit per wire; the output for wire 0 is dropped.  So output
// wire i is a function of input wires 0..i+1 (the shape of shortcut Collatz).
// Usage: ./zoo n [K] [list]   K = largest block length tried by the width prover.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static int n, nx[8][2], ou[8][2], quiet[8];
#define CAP 110

static int canonical(void){ // states numbered in BFS order from 0, all reachable
  int seen=1, next=1;
  for(int q=0;q<n;q++){ if(q>=next) return 0;
    for(int b=0;b<2;b++){ int t=nx[q][b]; if(t>next) return 0; if(t==next) next++; } }
  (void)seen; return next==n;
}
static int zero_ok(void){ // every state's run on false wires ends in a silent loop
  for(int q=0;q<n;q++){ int s=q; for(int i=0;i<n;i++) s=nx[s][0];
    int ok=1,t=s; for(int i=0;i<n;i++){ if(ou[t][0]) ok=0; t=nx[t][0]; } quiet[q]=0; if(!ok) return 0; }
  for(int q=0;q<n;q++){ int t=q,ok=1; for(int i=0;i<2*n;i++){ if(ou[t][0]) ok=0; t=nx[t][0]; } quiet[q]=ok; }
  return 1;
}
static inline int width(u128 x){ int w=0; while(x){w++;x>>=1;} return w; }
static u128 step(u128 x){ // returns ~0 on overflow
  int q=0,i=0; u128 y=0;
  for(;;){ if((x>>i)==0 && quiet[q]) break; if(i>=CAP) return ~(u128)0;
    int b=(x>>i)&1; if(ou[q][b] && i>0) y|=(u128)1<<(i-1); q=nx[q][b]; i++; }
  return y;
}
// 0 = enters a cycle, 1 = exceeded CAP wires, 2 = step limit
static int orbit(u128 x,int limit,u128*cycmin,int*cyclen){
  u128 slow=x,fast=x; 
  for(int t=0;t<limit;t++){ fast=step(fast); if(fast==~(u128)0) return 1; fast=step(fast); if(fast==~(u128)0) return 1;
    slow=step(slow); if(slow==fast){ u128 m=slow,c=step(slow); int L=1; while(c!=slow){ if(c<m)m=c; c=step(c); L++; } *cycmin=m;*cyclen=L; return 0; } }
  return 2;
}
// width prover: is width(F^k x) <= width(x) for every nonzero finite x ?
static int kk; 
typedef struct { unsigned char q[12]; unsigned char act; } CS; // act = number of layers that have consumed a wire
static long enc(CS*c){ long e=c->act; for(int j=0;j<kk;j++) e=e*n+c->q[j]; return e; }
static int feed(CS*c,int b){ // returns final-layer output or -1 if none emitted
  for(int j=0;j<kk;j++){ int first=(c->act<=j); int o=ou[c->q[j]][b]; c->q[j]=nx[c->q[j]][b]; if(first){ c->act=j+1; return -1; } b=o; }
  return b;
}
static unsigned char *vis; static CS *stk;
static int width_prover(int k){ kk=k; long tot=(long)(k+1); for(int j=0;j<k;j++) tot*=n;
  vis=calloc(tot,1); stk=malloc(sizeof(CS)*tot); long sp=0; CS s0; memset(&s0,0,sizeof s0); vis[enc(&s0)]=1; stk[sp++]=s0; int ok=1;
  while(sp&&ok){ CS c=stk[--sp];
    for(int b=0;b<2;b++){ CS d=c; feed(&d,b); long e=enc(&d); if(!vis[e]){vis[e]=1; stk[sp++]=d;} }
    CS d=c; feed(&d,1); for(int i=0;i<k;i++) feed(&d,0);
    // now all later outputs must be zero: follow zero run for tot+1 steps (bounded by state count; use n^k*2 cap)
    long lim=1; for(int j=0;j<k;j++) lim*=n; lim+=2;
    for(long i=0;i<lim;i++){ int o=feed(&d,0); if(o==1){ok=0;break;} }
  }
  free(vis); free(stk); return ok;
}
int main(int argc,char**argv){ n=atoi(argv[1]); int K=argc>2?atoi(argv[2]):6; int list=argc>3;
  long total=1; for(int i=0;i<2*n;i++) total*=2*n;
  long cnt=0,czero=0,conv=0,proved=0,div=0,slowc=0; long byk[16]={0};
  for(long code=0;code<total;code++){ long c=code; for(int q=0;q<n;q++)for(int b=0;b<2;b++){ int v=c%(2*n); c/=2*n; nx[q][b]=v/2; ou[q][b]=v&1; }
    if(!canonical()) continue; cnt++; if(!zero_ok()) continue; czero++;
    int bad=0; u128 cm; int cl; int maxcl=0; u128 worst=0;
    for(u128 x=0;x<4096 && !bad;x++){ int r=orbit(x,3000,&cm,&cl); if(r){bad=r; worst=x;} else if(cl>maxcl) maxcl=cl; }
    if(bad){ div++; if(list) printf("OPEN-%s code=%ld first=%ld\n",bad==1?"GROW":"SLOW",code,(long)worst); if(bad==2)slowc++; continue; }
    conv++; int pk=0; for(int k=1;k<=K;k++) if(width_prover(k)){pk=k;break;}
    if(pk){proved++; byk[pk]++;} else if(list) printf("CONV-UNPROVED code=%ld maxcyc=%d\n",code,maxcl);
  }
  printf("n=%d machines(canonical)=%ld zero-preserving=%ld\n all tested inputs cycle=%ld (width-certified=%ld, uncertified=%ld)\n some input not resolved=%ld (step-limit %ld)\n",n,cnt,czero,conv,proved,conv-proved,div,slowc);
  for(int k=1;k<=K;k++) printf("  k=%d:%ld",k,byk[k]); printf("\n"); return 0; }
