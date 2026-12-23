// Random seeds: ratio of final cycle width and of largest width to seed width; number of ones; transient length.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXW 16384
static int nxt[3][2], out[3][2];
typedef struct { unsigned char b[MAXW]; int n; } W;
static void tick(const W*x, W*y){ int q=0; int n=x->n; int top=0; for(int i=0;i<n+3;i++){ int b=i<n?x->b[i]:0; int o=out[q][b]; q=nxt[q][b]; if(i){ y->b[i-1]=o; if(o) top=i; } } y->n=top; }
static int eq(const W*a,const W*b){ return a->n==b->n && memcmp(a->b,b->b,a->n)==0; }
static uint64_t s=88172645463325252ULL; static inline uint64_t rnd(){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
static W h[7], cur, nx;
int main(int argc,char**argv){ long code=13814; int n=atoi(argv[1]); int trials=atoi(argv[2]); double dens=argc>3?atof(argv[3]):0.5;
  for(int q=0;q<3;q++)for(int b=0;b<2;b++){ int v=code%6; code/=6; nxt[q][b]=v/2; out[q][b]=v&1; }
  double sf=0,sm=0,st=0; int mxm=0,mnf=1<<30,mxf=0,mxt=0; 
  for(int r=0;r<trials;r++){ for(int i=0;i<n;i++) cur.b[i]=((rnd()>>11)*(1.0/9007199254740992.0))<dens; cur.b[n-1]=1; cur.n=n; int mw=n; int t=0;
    for(;;){ h[t%7]=cur; tick(&cur,&nx); cur=nx; t++; if(cur.n>mw) mw=cur.n; if(cur.n<2) break; if(t>=6 && eq(&cur,&h[(t-6)%7])) break; if(t>200*n){ printf("NO RETURN\n"); break; } }
    int fw=0; for(int k=0;k<6;k++){ if(cur.n>fw) fw=cur.n; tick(&cur,&nx); cur=nx; }
    sf+=fw; sm+=mw; st+=t; if(mw>mxm) mxm=mw; if(fw<mnf) mnf=fw; if(fw>mxf) mxf=fw; if(t>mxt) mxt=t; }
  printf("n=%d density %.2f trials %d: final cycle width mean %.3fn (min %.3fn max %.3fn); largest width mean %.3fn max %.3fn; transient mean %.2fn max %.2fn\n",n,dens,trials,sf/trials/n,(double)mnf/n,(double)mxf/n,sm/trials/n,(double)mxm/n,st/trials/n,(double)mxt/n);
  return 0; }
