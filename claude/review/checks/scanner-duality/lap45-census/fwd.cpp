// fwd.cpp: machine 1494, bottom-up census of the cycles of lap p up to a chosen width.
// A point x with F^p(x) = x is fixed by its parity word w (bit t = lowest bit of F^t(x)). Column j+1 of the orbit follows from
// column j and the scan states before it, so every word w has exactly one upward continuation, and w belongs to a cycle whose
// rows fit in fewer than D columns exactly when that continuation reaches "all 45 states 0 and all 45 cells 0" within D columns.
// One word per necklace (rotation class) of p-bit words is tested, 64*NV words at a time (one bit per word).
// Output: "point j w" = the continuation of word w (hex; letter 1 of the necklace is the highest bit) is dead at column j (j a multiple of 16; the exact width comes from replaying w).
// Work is cut by the first PB letters of the necklace into 2^PB blocks; finished blocks are appended to the progress file and skipped on a rerun.
// Usage: fwd p D [threads] [progress file] [PB, default 16] [first block] [number of blocks]
// Build: g++ -O3 -march=native -pthread -DNV=4 -o fwd fwd.cpp   (NV = 64-bit words per vector: 2 for NEON, 4 for AVX2, 8 for AVX-512)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <thread>
#include <mutex>
#include <atomic>
#include <chrono>
#include <algorithm>
using namespace std; typedef uint64_t L;
#ifndef NV
#define NV 4
#endif
typedef L V __attribute__((vector_size(8*NV)));
static const int LANES=64*NV, CK=16;   // D is rounded down to a multiple of CK
static int p,D,PB; static long NB,b0,b1; static mutex mo; static atomic<long> nextB(0); static atomic<uint64_t> total(0),hits(0),blocksDone(0);
static vector<char> doneB; static FILE*pf=0;
struct Batch{ L w[LANES]; int n=0; vector<pair<int,L>> found; };
static void run(Batch&B){ int n=B.n; if(!n) return; B.n=0;
  V c[64],s1[64],z[64],live; memset(&live,0,sizeof live);   // s1 = "state is 1", z = "state is 1 or 2"
  for(int k=0;k<n;k++) live[k>>6]|=1ull<<(k&63);
  { L buf[64][NV]; memset(buf,0,sizeof buf); for(int k=0;k<n;k++){ L w=B.w[k]; int i=k>>6; L bit=1ull<<(k&63); for(int t=0;t<p;t++) buf[t][i]|=(L)(-(int64_t)((w>>t)&1))&bit; }
    for(int t=0;t<p;t++){ memcpy(&c[t],buf[t],sizeof(V)); memset(&s1[t],0,sizeof(V)); memset(&z[t],0,sizeof(V)); } }
  for(int j=CK;j<=D;j+=CK){
    for(int i=0;i<CK;i++){ V c0=c[0]; for(int t=0;t<p;t++){ V a=c[t]&~z[t], b=s1[t]&~c[t]; V cn=(t+1<p?c[t+1]:c0); V ab=a|b; s1[t]=a; z[t]=ab; c[t]=cn^ab; } }
    V any; memset(&any,0,sizeof any); for(int t=0;t<p;t++) any|=c[t]|z[t];   // the dead state is absorbing, so a check every CK columns loses nothing
    V dead=~any&live; bool some=false; for(int i=0;i<NV;i++) some|=dead[i]!=0;
    if(some){ bool left=false; for(int i=0;i<NV;i++){ for(L x=dead[i];x;x&=x-1) B.found.push_back({j,B.w[i*64+__builtin_ctzll(x)]}); live[i]&=~dead[i]; left|=live[i]!=0; } if(!left) break; }
  } }
struct Gen{ Batch B; int a[70]; uint64_t cnt;
  void gen(int t,int q,L w){ if(t>p){ if(p%q==0){ B.w[B.n++]=w; cnt++; if(B.n==LANES) run(B); } return; }
    int z=a[t-q]; a[t]=z; gen(t+1,q,w|((L)z<<(p-t))); if(!z){ a[t]=1; gen(t+1,t,w|(1ull<<(p-t))); } } };
static void worker(){ Gen G; Batch&B=G.B; int*a=G.a; a[0]=0;
  for(;;){ long blk=nextB++; if(blk>=b1) break; if(doneB[blk]) continue;
    int q=1; bool ok=true; L w=0; for(int t=1;t<=PB;t++){ a[t]=(blk>>(PB-t))&1; w|=(L)a[t]<<(p-t); if(t>1){ if(a[t]<a[t-q]){ ok=false; break; } if(a[t]>a[t-q]) q=t; } }
    G.cnt=0; if(ok){ G.gen(PB+1,q,w); run(B); } uint64_t cnt=G.cnt;
    { lock_guard<mutex> l(mo); if(pf){ fprintf(pf,"block %d %d %d %ld %llu",p,D,PB,blk,(unsigned long long)cnt); for(auto&x:B.found) fprintf(pf," %d:%llx",x.first,(unsigned long long)x.second); fprintf(pf,"\n"); fflush(pf); }
      for(auto&x:B.found){ printf("point %d %llx\n",x.first,(unsigned long long)x.second); fflush(stdout); } hits+=B.found.size(); total+=cnt; blocksDone++; B.found.clear(); } } }
int main(int c,char**v){ p=atoi(v[1]); D=atoi(v[2])/CK*CK; int NT=c>3&&atoi(v[3])>0?atoi(v[3]):thread::hardware_concurrency(); string f=c>4?v[4]:"-"; PB=min(p-1,c>5?atoi(v[5]):16); NB=1L<<PB; b0=c>6?atol(v[6]):0; b1=c>7?min(NB,b0+atol(v[7])):NB; nextB=b0; doneB.assign(NB,0);
  long skipped=0;
  if(f!="-"){ FILE*in=fopen(f.c_str(),"r"); if(in){ char*line=0; size_t cap=0; while(getline(&line,&cap,in)>0){ int P,d,pb,off=0; long blk; unsigned long long cnt; if(sscanf(line,"block %d %d %d %ld %llu%n",&P,&d,&pb,&blk,&cnt,&off)==5&&P==p&&d==D&&pb==PB&&blk>=0&&blk<NB&&!doneB[blk]){ doneB[blk]=1; if(blk>=b0&&blk<b1){ skipped++; total+=cnt; char*s=line+off; int j; unsigned long long w; int k; while(sscanf(s," %d:%llx%n",&j,&w,&k)==2){ printf("point %d %llx\n",j,w); hits++; s+=k; } } } } free(line); fclose(in); } pf=fopen(f.c_str(),"a"); }
  if(skipped) fprintf(stderr,"resuming: %ld blocks already done\n",skipped);
  auto t0=chrono::steady_clock::now(); vector<thread> th; for(int i=0;i<NT;i++) th.emplace_back(worker);
  thread mon([&]{ long last=-1; for(;;){ this_thread::sleep_for(chrono::seconds(60)); long nb=nextB.load(); if(nb>=b1+NT) break; if(nb!=last){ fprintf(stderr,"  %.0f s: block %ld of %ld..%ld, necklaces %.4g, points %llu\n",chrono::duration<double>(chrono::steady_clock::now()-t0).count(),min(nb,b1),b0,b1,(double)total.load(),(unsigned long long)hits.load()); last=nb; } } });
  for(auto&t:th) t.join(); mon.detach();
  printf("done p %d D %d blocks %ld..%ld of %ld: necklaces %llu, points %llu, %.1f s on %d threads\n",p,D,b0,b1,NB,(unsigned long long)total.load(),(unsigned long long)hits.load(),chrono::duration<double>(chrono::steady_clock::now()-t0).count(),NT); if(pf) fclose(pf); return 0; }
