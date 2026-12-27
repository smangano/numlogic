// 1494 with the lowest bit forgotten: x = 2y + b with b free at each tick. Then y' = scan_q(y) >> 1 with q = A (b = 0) or B (b = 1).
// Try every periodic choice word of length p (up to rotation) from y = 0 and report those whose width keeps growing.
#include <bits/stdc++.h>
#include <thread>
using namespace std;
int main(int c,char**a){ int P=atoi(a[1]),T=atoi(a[2]); for(int p=1;p<=P;p++){ int found=0; for(uint32_t w=1;w<(1u<<p);w++){ bool mn=true; for(int r=1;r<p&&mn;r++){ uint32_t z=((w>>r)|(w<<(p-r)))&((1u<<p)-1); if(z<=w) mn=false; } if(!mn) continue;
      vector<char> y,z; size_t mw=0,half=0; for(int t=0;t<T;t++){ int q=(w>>(t%p))&1; z.clear(); for(size_t i=0;i<y.size()||q;i++){ int b=i<y.size()?y[i]:0; int e=q==0?b:!b; z.push_back(e); q=e?(q+1)%3:0; } while(!z.empty()&&!z.back()) z.pop_back(); y.assign(z.begin()+(z.empty()?0:1),z.end()); mw=max(mw,y.size()); if(t==T/2) half=mw; if(y.size()>400) break; }
      if(mw>half+20||mw>400){ found++; if(found<=6){ printf("p %d choices ",p); for(int i=0;i<p;i++) putchar('0'+((w>>i)&1)); printf(" widest %zu after %d ticks\n",mw,T); } } }
    printf("p %d: %d growing choice words\n",p,found); fflush(stdout); } }
