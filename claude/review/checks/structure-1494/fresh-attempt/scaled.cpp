// closed block families: U subset {0,1}^l, W subset {A,B,C}^k, closed under Run(w,u)=(w',u'), containing 0^l, A^k and a given u.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <unordered_set>
#include <unordered_map>
#include <algorithm>
using namespace std; typedef uint64_t u64;
static uint8_t O8[3][256],N8[3][256];
static inline int scan(int q,u64&x,int l){ // in place, returns out state
  u64 y=0;int i=0;
  for(;i+8<=l;i+=8){int b=x>>i&255;y|=(u64)O8[q][b]<<i;q=N8[q][b];}
  for(;i<l;i++){int b=x>>i&1,o; if(q==0){o=b;q=b;}else if(q==1){o=!b;q=b?0:2;}else{o=!b;q=0;} y|=(u64)o<<i;}
  x=y;return q;}
int main(int c,char**v){int l=atoi(v[1]),k=atoi(v[2]),cap=atoi(v[3]);
 for(int q=0;q<3;q++)for(int b=0;b<256;b++){int s=q,o=0;for(int i=0;i<8;i++){int x=b>>i&1,y;if(s==0){y=x;s=x;}else if(s==1){y=!x;s=x?0:2;}else{y=!x;s=0;}o|=y<<i;}O8[q][b]=o;N8[q][b]=s;}
 // state words as base 4 in u64 (k<=32)
 int best=1<<30;long found=0;
 for(u64 u0=1;u0<(1ull<<l);u0++){
  vector<u64>U{0,u0};vector<u64>W{0};unordered_set<u64>SU{0,u0},SW{0};
  bool ok=true;
  // process all pairs incrementally
  size_t iu=0,iw=0; // pairs with u<iu and w<iw done
  while(ok&&(iu<U.size()||iw<W.size())){
    size_t nu=U.size(),nw=W.size();
    for(size_t a=0;a<nw&&ok;a++)for(size_t b=0;b<nu;b++){ if(a<iw&&b<iu)continue;
      u64 x=U[b],w=W[a],r=0;for(int t=0;t<k;t++){int q=scan(w>>(2*t)&3,x,l);r|=(u64)q<<(2*t);}
      if(SU.insert(x).second)U.push_back(x); if(SW.insert(r).second)W.push_back(r);
      if((int)(U.size()+W.size())>cap){ok=false;break;}}
    iu=nu;iw=nw;}
  if(ok){found++; if(found<=6||(int)(U.size()+W.size())<best){best=min(best,(int)(U.size()+W.size()));
     if((int)U.size()<(1<<l))printf("PROPER ");printf("l=%d k=%d u=",l,k);for(int i=0;i<l;i++)putchar('0'+(u0>>i&1));printf(" |U|=%zu |W|=%zu  W:",U.size(),W.size());
     if(W.size()<=6)for(u64 w:W){putchar(' ');for(int t=0;t<k;t++)putchar("ABC"[w>>(2*t)&3]);}
     if(U.size()<=6){printf("  U:");for(u64 x:U){putchar(' ');for(int i=0;i<l;i++)putchar('0'+(x>>i&1));}}
     puts("");}}
 }
 printf("l=%d k=%d cap=%d: %ld seeds with small closure\n",l,k,cap,found);
}
