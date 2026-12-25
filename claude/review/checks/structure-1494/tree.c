// tree.c - backward tree of a ring configuration of the one-way automaton of machine 1494.
// Letters: 0=(0,A) 1=(1,A) 2=(1,B) 3=(0,C).  Root: a parity word (cells (0,A) or (1,B)) repeated to p cells.
// Finds configurations in the backward tree that are again parity words (all letters 0 or 2): these are cycles
// of period dividing p whose top part is the root cycle.  Usage: ./tree p rootword maxnodes [maxdepth]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned char u8;
static int p; static long nodes=0,maxnodes; static int maxdepth; static long found=0;
static long bydepth[100000]; static int deepest=0;
static void rec(const u8*tau,int depth);
// enumerate preimages of tau by assigning B_0 and choices
static void enumerate(const u8*tau,int depth,int t,int B0,int Bt,u8*pre){
  if(nodes>=maxnodes) return;
  if(t==p){ if(Bt!=B0) return; rec(pre,depth+1); return; }
  int tt=tau[t];
  // pre[t]=(B_t,R_t)
  if(tt==2){ pre[t]=Bt?1:0; enumerate(tau,depth,t+1,B0,1,pre); }            // R=A, B_{t+1}=1
  else if(tt==3){ if(!Bt) return; pre[t]=2; enumerate(tau,depth,t+1,B0,1,pre); } // R=B needs B_t=1
  else if(tt==1){ pre[t]=Bt?2:3; enumerate(tau,depth,t+1,B0,0,pre); }       // R=B if B_t=1 else C ; B_{t+1}=0
  else { pre[t]=Bt?1:0; enumerate(tau,depth,t+1,B0,0,pre);                  // plain
         if(!Bt){ pre[t]=3; enumerate(tau,depth,t+1,B0,1,pre); } }           // reset: R=C, B_{t+1}=1
}
static void rec(const u8*tau,int depth){
  nodes++; if(depth<100000) bydepth[depth]++; if(depth>deepest) deepest=depth;
  int ia=1; for(int t=0;t<p;t++) if(tau[t]==1||tau[t]==3){ia=0;break;}
  if(ia&&depth>0){ found++; printf("IA depth %d ",depth); for(int t=0;t<p;t++) putchar(tau[t]?'1':'0'); putchar('\n'); fflush(stdout); }
  if(depth>=maxdepth) return;
  u8 pre[256]; u8 loc[256]; memcpy(loc,tau,p);
  for(int B0=0;B0<2;B0++) enumerate(loc,depth,0,B0,B0,pre);
}
int main(int c,char**v){ p=atoi(v[1]); const char*w=v[2]; maxnodes=atol(v[3]); maxdepth=c>4?atoi(v[4]):99999; int L=strlen(w);
  u8 root[256]; int letters=(c>5);   // 6th argument: root given in ring letters 0..3 instead of a parity word
  for(int t=0;t<p;t++) root[t]=letters?(w[t%L]-'0'):((w[t%L]=='1')?2:0);
  rec(root,0);
  printf("nodes %ld deepest %d parity-word nodes %ld%s\n",nodes,deepest,found,nodes>=maxnodes?" (node cap reached)":"");
  printf("nodes by depth:"); for(int d=0;d<=deepest&&d<400;d++) printf(" %ld",bydepth[d]); printf("\n");
  return 0; }
