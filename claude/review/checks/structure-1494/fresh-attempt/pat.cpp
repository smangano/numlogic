// starts whose past list is u v^k w (short patterns): climb and fate under the tick of 1494
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <string>
using namespace std;
typedef unsigned char u8;
const int MX=6000;
// row as a byte per bit, low first
struct Row{int w; u8 b[MX];};
static void G(Row&r){int s=0;int i=0;for(;i<r.w||s;i++){int b=i<r.w?r.b[i]:0;int o;if(s==0){o=b;s=b;}else if(s==1){o=1-b;s=b?0:2;}else{o=1-b;s=0;}r.b[i]=o;}r.w=i;while(r.w&&!r.b[r.w-1])r.w--;}
static void F(Row&r){G(r);if(r.w){memmove(r.b,r.b+1,r.w-1);r.w--;}}
static void build(const vector<int>&L,Row&r){r.w=0;for(int j=(int)L.size()-1;j>=0;j--){G(r);int l=L[j];if(r.w)memmove(r.b+l+1,r.b,r.w);for(int i=0;i<l;i++)r.b[i]=1;r.b[l]=0;r.w=r.w?r.w+l+1:l;}}
int main(int c,char**v){int k=atoi(v[1]),VL=atoi(v[2]),WL=atoi(v[3]),V=atoi(v[4]),part=atoi(v[5]),parts=atoi(v[6]);
 vector<vector<int>> vs,ws;ws.push_back({});
 auto gen=[&](int len,vector<vector<int>>&out){int n=1;for(int i=0;i<len;i++)n*=V+1;for(int a=0;a<n;a++){vector<int>q;int z=a;for(int i=0;i<len;i++){q.push_back(z%(V+1));z/=V+1;}out.push_back(q);}};
 for(int l=1;l<=VL;l++)gen(l,vs);for(int l=1;l<=WL;l++)gen(l,ws);
 vector<long> hist(400);long N=0;static Row r;int best=0;long idx=0;long live=0;
 for(auto&vv:vs)for(auto&ww:ws){ if((idx++)%parts!=part)continue; vector<int>L;for(int i=0;i<k;i++)L.insert(L.end(),vv.begin(),vv.end());L.insert(L.end(),ww.begin(),ww.end());
   while(L.size()&&L.back()==0)L.pop_back(); if(L.empty())continue;
   build(L,r);int w0=r.w,pk=w0,pt=0,t=0;
   while(r.w>=40&&t<20000&&r.w<MX-10){F(r);t++;if(r.w>pk){pk=r.w;pt=t;}}
   N++;int h=pk-w0;hist[min(h,399)]++;
   if(h>=best+0&&h>18){best=h;printf("climb %d from %d at tick %d end t=%d: v=",h,w0,pt,t);for(int z:vv)printf("%d ",z);printf("| w=");for(int z:ww)printf("%d ",z);printf("\n");}
   if(t>=20000){live++; if(live<=5){printf("still wide after %d ticks: width %d start %d v=",t,r.w,w0);for(int z:vv)printf("%d ",z);printf("| w=");for(int z:ww)printf("%d ",z);printf("\n");}}
 }
 printf("N=%ld live=%ld tail:",N,live);long s=0;for(int h=399;h>=0;h--){s+=hist[h];if(h%4==0&&s)printf(" >=%d:%ld",h,s);}printf("\n");}
