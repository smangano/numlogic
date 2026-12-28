// 1494: which inputs x < 2^L realize the move word SGGGSSGS (record 52) from their first tick; and record 1 on 0x742ef3.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
typedef unsigned __int128 u;
static const int NX[3][2]={{0,1},{2,0},{0,0}}, EM[3][2]={{0,1},{1,0},{1,0}};
static u F(u x){ int q=0; u out=0; int j=0; while((x>>j)||q){ int b=(int)((x>>j)&1); out|=(u)EM[q][b]<<j; q=NX[q][b]; j++; } return out>>1; }
static int w(u x){ int n=0; while(x){n++;x>>=1;} return n; }
int main(int argc,char**argv){ int L=argc>1?atoi(argv[1]):26; const int W[8]={-2,1,1,1,-2,-2,1,-2};
  long cnt=0; int byw[64]={0};
  for(uint64_t x=0;x<(1ull<<L);x++){ u y=x; int ok=1; for(int i=0;i<8&&ok;i++){ u z=F(y); if(w(z)-w(y)!=W[i]) ok=0; y=z; }
    if(ok){ cnt++; byw[w(x)]++; if(cnt<=12) printf("realizes SGGGSSGS: %llu (width %d)\n",(unsigned long long)x,w(x)); } }
  printf("total below 2^%d: %ld; by width:",L,cnt); for(int i=0;i<64;i++) if(byw[i]) printf(" %d:%d",i,byw[i]); puts("");
  u y=0x742ef3; int ok=1; printf("0x742ef3 moves:"); for(int i=0;i<40;i++){ u z=F(y); int m=w(z)-w(y); printf("%c", m==1?'G':m==-2?'S':'?'); if(m!=((i%4==0)?-2:1)) ok=0; y=z; } printf("  (SGGG)^10: %s, start width %d\n", ok?"yes":"no", w((u)0x742ef3));
  y=0x1282ff; y=F(F(y)); printf("F^2(0x1282ff) = 0x%llx\n",(unsigned long long)y); }
