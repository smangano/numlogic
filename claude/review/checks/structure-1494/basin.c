// basin.c - every ring configuration of the one-way automaton of machine 1494 that eventually dies (reaches all (0,A)),
// listed level by level backward from the dead configuration.  Letters: 0=(0,A) 1=(1,A) 2=(1,B) 3=(0,C).
// A node at depth d that uses only letters 0 and 2 is the parity word of a cycle of largest width d.
// Usage: ./basin P [maxdepth] [list]     (P <= 64)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { uint64_t lo, hi; } cfg;   // letter t = ((hi>>t)&1)*2 + ((lo>>t)&1)
static int p;
static cfg *cur, *nxt; static size_t ncur, nnxt, capn;
static void push(cfg c){ if(nnxt==capn){ capn*=2; nxt=realloc(nxt,capn*sizeof(cfg)); if(!nxt){fprintf(stderr,"oom\n");exit(1);} } nxt[nnxt++]=c; }
static uint8_t tau[64], pre[64];
static void enumerate(int t,int B0,int Bt){
  if(t==p){ if(Bt!=B0) return; cfg c={0,0}; for(int i=0;i<p;i++){ c.lo|=(uint64_t)(pre[i]&1)<<i; c.hi|=(uint64_t)(pre[i]>>1)<<i; } push(c); return; }
  int tt=tau[t];
  if(tt==2){ pre[t]=Bt?1:0; enumerate(t+1,B0,1); }
  else if(tt==3){ if(!Bt) return; pre[t]=2; enumerate(t+1,B0,1); }
  else if(tt==1){ pre[t]=Bt?2:3; enumerate(t+1,B0,0); }
  else { pre[t]=Bt?1:0; enumerate(t+1,B0,0);
         if(!Bt){ pre[t]=3; enumerate(t+1,B0,1); } }
}
int main(int c,char**v){ p=atoi(v[1]); int maxdepth=c>2?atoi(v[2]):100000; int list=c>3;
  capn=1<<20; cur=malloc(capn*sizeof(cfg)); nxt=malloc(capn*sizeof(cfg)); size_t capc=capn;
  ncur=1; cur[0]=(cfg){0,0}; long total=1, totpar=1; uint64_t mask=(p==64)?~0ULL:((1ULL<<p)-1);
  for(int d=1;d<=maxdepth&&ncur;d++){
    nnxt=0;
    for(size_t i=0;i<ncur;i++){
      for(int t=0;t<p;t++) tau[t]=((cur[i].hi>>t)&1)*2+((cur[i].lo>>t)&1);
      for(int B0=0;B0<2;B0++) enumerate(0,B0,B0);
    }
    // drop the dead configuration itself (its own preimage at depth 1)
    size_t k=0; long par=0;
    for(size_t i=0;i<nnxt;i++){ if(nxt[i].lo==0&&nxt[i].hi==0) continue;
      // parity type: letters 0 or 2 only  <=> lo==0
      if(nxt[i].lo==0){ par++; if(list){ printf("D %d ",d); for(int t=0;t<p;t++) putchar(((nxt[i].hi>>t)&1)?'1':'0'); putchar('\n'); } }
      nxt[k++]=nxt[i]; }
    nnxt=k; total+=nnxt; totpar+=par;
    if(!list || 1) fprintf(stderr,"depth %d nodes %zu parity %ld\n",d,nnxt,par);
    cfg*tmp=cur; cur=nxt; nxt=tmp; size_t tc=capc; capc=capn; capn=tc; ncur=nnxt;
  }
  fprintf(stderr,"p=%d total basin %ld parity-type %ld\n",p,total,totpar);
  return 0; }
