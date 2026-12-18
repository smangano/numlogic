// Cycles of the ternary-truncated shortcut map G_s on Z/3^s:
//   a -> a/2            if the canonical representative a in [0,3^s) is even
//   a -> (3a+1)/2 mod 3^s   if it is odd
// Reports every cycle (by its minimum) and its length.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  int s=atoi(argv[1]);
  uint64_t M=1; for(int i=0;i<s;i++) M*=3;
  uint32_t *mark=calloc(M,sizeof(uint32_t)); // 0 unvisited, else id of walk
  uint8_t *done=calloc(M,1);
  uint32_t id=0; long ncyc=0;
  for(uint64_t st=0; st<M; st++){
    if(done[st]) continue;
    id++;
    uint64_t a=st;
    while(!done[a] && mark[a]!=id){ mark[a]=id; a = (a%2==0)? a/2 : ((3*a+1)/2)%M; }
    if(!done[a]){ // new cycle found through a
      uint64_t mn=a, len=0, b=a, mx=a;
      do{ if(b<mn) mn=b; if(b>mx) mx=b; len++; b=(b%2==0)? b/2 : ((3*b+1)/2)%M; }while(b!=a);
      ncyc++;
      if(ncyc<=40) printf("  s=%d cycle min=%llu max=%llu len=%llu\n",s,(unsigned long long)mn,(unsigned long long)mx,(unsigned long long)len);
    }
    // mark the walk as done
    a=st;
    while(!done[a]){ done[a]=1; a=(a%2==0)? a/2 : ((3*a+1)/2)%M; }
  }
  printf("s=%d M=%llu cycles=%ld\n",s,(unsigned long long)M,ncyc);
  return 0;
}
