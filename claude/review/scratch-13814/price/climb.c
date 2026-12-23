// Stochastic search for seeds of a given width whose orbit reaches the largest width (or runs longest).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXW 4096
static int nxt[3][2], out[3][2];
typedef struct { unsigned char b[MAXW]; int n; } W;
static void tick(const W*x, W*y){ int q=0; int n=x->n; int top=0; for(int i=0;i<n+3;i++){ int b=i<n?x->b[i]:0; int o=out[q][b]; q=nxt[q][b]; if(i){ y->b[i-1]=o; if(o) top=i; } } y->n=top; }
static int eq(const W*a,const W*b){ return a->n==b->n && memcmp(a->b,b->b,a->n)==0; }
// returns max width; *trans = ticks until a six-tick return is seen
static int run(const unsigned char*seed,int n,int*trans,int cap){ static W h[7]; W cur; memcpy(cur.b,seed,n); cur.n=n; while(cur.n>0&&!cur.b[cur.n-1]) cur.n--; int mw=cur.n; int t=0;
  for(;;){ h[t%7]=cur; W nx; tick(&cur,&nx); cur=nx; t++; if(cur.n>mw) mw=cur.n; if(cur.n<2){break;} if(t>=6 && eq(&cur,&h[(t-6)%7])) break; if(t>=cap||cur.n>MAXW-8){ *trans=-1; return mw; } }
  *trans=t; return mw; }
static uint64_t s=88172645463325252ULL; static inline uint64_t rnd(){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
int main(int argc,char**argv){ long code=13814; int n=atoi(argv[1]); int restarts=atoi(argv[2]); int iters=atoi(argv[3]); int mode=argc>4?atoi(argv[4]):0; if(argc>5) s=strtoull(argv[5],0,10);
  for(int q=0;q<3;q++)for(int b=0;b<2;b++){ int v=code%6; code/=6; nxt[q][b]=v/2; out[q][b]=v&1; }
  int best=0, bestT=0; unsigned char bs[MAXW];
  for(int r=0;r<restarts;r++){ unsigned char x[MAXW]; for(int i=0;i<n;i++) x[i]=rnd()&1; x[n-1]=1; int T; int sc=run(x,n,&T,100000); int cur=mode?T:sc;
    for(int it=0;it<iters;it++){ unsigned char y[MAXW]; memcpy(y,x,n); int k=1+(rnd()%3); for(int j=0;j<k;j++){ int p=rnd()%(n-1); y[p]^=1; } int T2; int sc2=run(y,n,&T2,100000); if(T2<0){ printf("NO RETURN within cap: "); for(int i=0;i<n;i++) putchar('0'+y[i]); printf("\n"); fflush(stdout); }
      int v=mode?T2:sc2; if(v>=cur){ cur=v; memcpy(x,y,n); T=T2; sc=sc2; } }
    if((mode?T:sc)>(mode?bestT:best)){ best=sc; bestT=T; memcpy(bs,x,n); printf("n=%d restart %d: max width %d (2n%+d, ratio %.3f) transient %d (%.2fn) seed(low first) ",n,r,sc,sc-2*n,(double)sc/n,T,(double)T/n); for(int i=0;i<n;i++) putchar('0'+x[i]); printf("\n"); fflush(stdout); } }
  return 0; }
