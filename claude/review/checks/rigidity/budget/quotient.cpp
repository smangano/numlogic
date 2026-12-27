// Codex's quotient system (board, 27 Dec 14:11 UTC): y -> g_A(y) or g_B(y), g_q(y) = floor(scan(q,y)/2), from y = 0.
// 1. brute check: g_C = g_A on even y, g_B on odd y; F(x) >> n is g_A or g_B of x >> n for every x < 2^20 and n = 1..12.
// 2. exact reachable set R_c inside c bits. For each width: share of rows with a predecessor at all, share reached.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t L;
static L scan(int q,L y){ L o=0; for(int i=0;y||q;i++){ int b=y&1; y>>=1; int e=q?!b:b; o|=(L)e<<i; q=e?(q+1)%3:0; } return o; }
int main(int c,char**a){ int lo=atoi(a[1]),hi=atoi(a[2]); long bad=0; for(L y=0;y<(1<<20);y++) bad+=(scan(2,y)>>1)!=(scan(y&1,y)>>1); printf("g_C mismatches %ld\n",bad); bad=0;
  for(L x=0;x<(1<<20);x++){ L f=scan(0,x)>>1; for(int n=1;n<=12;n++){ L h=x>>n,z=f>>n; bad+=z!=(scan(0,h)>>1)&&z!=(scan(1,h)>>1); } } printf("projection mismatches %ld\n",bad);
  for(int C=lo;C<=hi;C+=2){ L N=1ull<<C; vector<bool> R(N,false),P(N,false); for(L y=0;y<N;y++) for(int q=0;q<2;q++){ L z=scan(q,y)>>1; if(z<N) P[z]=true; } vector<L> st{0}; R[0]=true; while(!st.empty()){ L y=st.back(); st.pop_back(); for(int q=0;q<2;q++){ L z=scan(q,y)>>1; if(z<N&&!R[z]){ R[z]=true; st.push_back(z);} } }
    printf("ceiling %d bits, width: reached/with a predecessor/all  ",C); for(int w=1;w<=C;w++){ L r=0,p=0; for(L y=1ull<<(w-1);y<(1ull<<w);y++){ r+=R[y]; p+=P[y]; } if(w<=6||w>C-5) printf(" %d: %.3f/%.3f",w,(double)r/(1ull<<(w-1)),(double)p/(1ull<<(w-1))); } L miss=0; int k=0; printf(" | first unreached with a predecessor:"); for(L y=1;y<N&&k<6;y++) if(P[y]&&!R[y]){ printf(" %llu",(unsigned long long)y); k++; } puts(""); fflush(stdout); } }
