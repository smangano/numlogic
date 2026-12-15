// excess.c - largest climb of a block above a long run of false wires: max over t of width(G^t B) - t - width(B),
// where G is the copy-flip scan without the drop.  Usage: ./excess 23
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#define MB 900
static int G(unsigned char*x,int w,unsigned char*y){ int q=0,i=0,top=0; for(;;){ int b=i<w?x[i]:0; if(i>=w&&q==0)break; int o; if(q==0){o=b;q=b?1:0;} else if(q==1){o=!b;q=b?0:2;} else {o=!b;q=0;} y[i]=o; if(o) top=i+1; i++; } return top; }
int main(int c,char**v){ int LB=atoi(v[1]); static unsigned char a[MB],b[MB]; int best=0;
  for(long B=1;B<(1L<<LB);B+=2){ int w=0; memset(a,0,64); for(int i=0;i<LB;i++){a[i]=(B>>i)&1; if(a[i])w=i+1;} int w0=w; unsigned char*p=a,*q=b; int ex=0,at=0;
    for(int t=1;t<=400;t++){ memset(q,0,w+3); w=G(p,w,q); unsigned char*r=p;p=q;q=r; if(w-t-w0>ex){ex=w-t-w0;at=t;} if(w-t-w0<ex-12) break; }
    if(ex>best){best=ex; printf("B=%ld width %d excess %d at tick %d\n",B,w0,ex,at); fflush(stdout);} } }
