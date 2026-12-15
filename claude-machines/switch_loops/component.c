// component.c - structure of the low pair graph of the carry switch (paper/switch-zero.md) at width k.
// Vertices: residues L mod Q = 2^k.  Edges: control a in {0,1}, M = (T(L) + a*Q/2) mod Q, N = T(M) mod Q,
// with a = 0 forbidden when L is odd and 3L+1 >= 2Q.  T is shortcut Collatz.
// Prints: how many residues 0 can reach, how many can reach 0, the size of their intersection (the strongly
// connected component of 0), and how many vertices outside that component lie on some cycle.
// With a third argument, a file of lines "k residue", also prints for each line whether 0 reaches that residue.
// Usage: ./component kmin kmax [file]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint32_t u32; typedef uint64_t u64;
static inline u64 T(u64 x){ return (x&1) ? (3*x+1)/2 : x/2; }
int main(int argc,char**argv){
  int k0=atoi(argv[1]),k1=atoi(argv[2]);
  for(int k=k0;k<=k1;k++){
    u64 Q=1ull<<k; u32 *s0=malloc(4*Q),*s1=malloc(4*Q); const u32 NONE=0xffffffffu;
    for(u64 L=0;L<Q;L++){ u64 t=T(L); int guard=(L&1)&&(3*L+1>=2*Q);
      s0[L]= guard?NONE:(u32)(T(t%Q)%Q); s1[L]=(u32)(T((t+Q/2)%Q)%Q); }
    // forward search from 0
    unsigned char *f=calloc(Q,1),*b=calloc(Q,1); u32 *st=malloc(4*Q); u64 top=0; f[0]=1; st[top++]=0; u64 nf=1;
    while(top){ u32 x=st[--top]; u32 y=s0[x]; if(y!=NONE&&!f[y]){f[y]=1;nf++;st[top++]=y;} y=s1[x]; if(!f[y]){f[y]=1;nf++;st[top++]=y;} }
    // reverse adjacency
    u32 *deg=calloc(Q+1,4);
    for(u64 L=0;L<Q;L++){ if(s0[L]!=NONE) deg[s0[L]+1]++; deg[s1[L]+1]++; }
    for(u64 i=0;i<Q;i++) deg[i+1]+=deg[i];
    u32 *rev=malloc(4*(u64)deg[Q]+4),*pos=malloc(4*Q); memcpy(pos,deg,4*Q);
    for(u64 L=0;L<Q;L++){ if(s0[L]!=NONE) rev[pos[s0[L]]++]=(u32)L; rev[pos[s1[L]]++]=(u32)L; }
    u64 nb=1; b[0]=1; top=0; st[top++]=0;
    while(top){ u32 x=st[--top]; for(u32 i=deg[x];i<deg[x+1];i++){ u32 y=rev[i]; if(!b[y]){b[y]=1;nb++;st[top++]=y;} } }
    u64 both=0,c[4]={0,0,0,0}; for(u64 L=0;L<Q;L++) if(f[L]&&b[L]){both++;c[L&3]++;}
    // cycles among vertices not reachable from 0: peel vertices with no predecessor inside the remaining set
    u32 *ind=calloc(Q,4); u64 rest=0;
    for(u64 L=0;L<Q;L++) if(!f[L]){ rest++; if(s0[L]!=NONE&&!f[s0[L]]) ind[s0[L]]++; if(!f[s1[L]]) ind[s1[L]]++; }
    top=0; for(u64 L=0;L<Q;L++) if(!f[L]&&ind[L]==0) st[top++]=(u32)L;
    u64 peeled=0;
    while(top){ u32 x=st[--top]; peeled++; u32 y=s0[x]; if(y!=NONE&&!f[y]&&--ind[y]==0) st[top++]=y; y=s1[x]; if(!f[y]&&--ind[y]==0) st[top++]=y; }
    printf("k=%2d  from 0: %llu  to 0: %llu of %llu  component of 0: %llu (%.4f)  by class mod 4: %llu %llu %llu %llu  outside vertices on or after an outside cycle: %llu\n",
      k,(unsigned long long)nf,(unsigned long long)nb,(unsigned long long)Q,(unsigned long long)both,(double)both/Q,
      (unsigned long long)c[0],(unsigned long long)c[1],(unsigned long long)c[2],(unsigned long long)c[3],(unsigned long long)(rest-peeled));
    if(argc>3){ FILE*fp=fopen(argv[3],"r"); int kk; unsigned long long v;
      while(fscanf(fp,"%d %llu",&kk,&v)==2) if(kk==k) printf("reach %d %llu %d\n",k,v,(int)f[v]); fclose(fp); }
    fflush(stdout);
    free(s0);free(s1);free(f);free(b);free(st);free(deg);free(rev);free(pos);free(ind);
  }
  return 0; }
