// count.cpp with work sharing: the exact census of lap p, same output. When cores fall idle,
// a busy core hands them the shallowest unexplored nodes of its branch, so one large top no longer runs on a single core.
// Usage: count p [seconds limit] [progress interval in seconds] [threads, default all cores]
// Build: g++ -O3 -march=native -pthread -o count count.cpp   (on a Mac: clang++ -O3 -std=c++17 -pthread -o count count.cpp)
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
#include <condition_variable>
using namespace std; typedef uint64_t L; int p; L m;
static inline L rot(L x,int g){return g?(((x>>g)|(x<<(p-g)))&m):x;}
static int lapOf(L x){ for(int g=1;g<=p;g++) if(p%g==0&&rot(x,g)==x) return g; return p; }
struct N{L u,v; int d,orb;};
struct alignas(128) Acc{ vector<double> lev=vector<double>(20000,0); map<int,double> hit; vector<pair<int,L>> found; atomic<uint64_t> nodes{0}; };
static vector<pair<L,int>> R; static atomic<size_t> nx(0); static mutex mq; static condition_variable cv; static deque<N> Q; static atomic<int> waiting(0); static bool done=false; static atomic<bool> stopNow(false); static int NT=4; static atomic<uint64_t> donated(0);
static void work(Acc&A){ vector<N> st; size_t base=0; uint64_t tick=0,local=0; struct Flush{Acc&A;uint64_t&n;~Flush(){A.nodes+=n;}} fl{A,local};
  for(;;){
    if(st.size()==base){ st.clear(); base=0; size_t i=nx++;
      if(i<R.size()) st.push_back({R[i].first,0,1,R[i].second});
      else { unique_lock<mutex> l(mq); waiting++; while(Q.empty()&&!done){ if(waiting==NT){ done=true; cv.notify_all(); break; } cv.wait(l); }
        if(Q.empty()) return; waiting--; st.push_back(Q.front()); Q.pop_front(); } }
    while(st.size()>base){ N q=st.back(); st.pop_back(); A.lev[q.d]+=q.orb; local++; L u=q.u;
      if(rot(u,1)==q.v){ int g=lapOf(u); A.hit[g]+=q.orb; if(g==p) A.found.push_back({q.d,u}); }
      L s=rot(u,1)^q.v,one=rot(s,p-1),need=one|(s&~u),zero=rot(~s&m&u,p-1);
      if(!(need&zero)){ L nn=~s&~u&m; if(!(nn&need&rot(need,1))){ L fr=m&~need&~zero; fr&=~(nn&rot(need,1)); fr&=~rot(nn&need,p-1);
        size_t b=st.size(); st.push_back({need,u,q.d+1,q.orb}); for(L x=fr;x;x&=x-1){ int t=__builtin_ctzll(x),pr=(t+p-1)%p,ne=(t+1)%p; size_t e=st.size(); for(size_t k=b;k<e;k++){ L w=st[k].u; if(((nn>>pr&1)&&(w>>pr&1))||((nn>>t&1)&&(w>>ne&1))) continue; st.push_back({w|(1ull<<t),u,q.d+1,q.orb}); } } } }
      if((++tick&65535)==0){ A.nodes.fetch_add(local,memory_order_relaxed); local=0; if(stopNow) return; size_t have=st.size()-base; if(waiting.load(memory_order_relaxed)>0&&have>=2){ size_t k=have/2; { lock_guard<mutex> l(mq); for(size_t j=0;j<k;j++) Q.push_back(st[base+j]); donated+=k; } base+=k; cv.notify_all(); if(base>4096&&base*2>st.size()){ st.erase(st.begin(),st.begin()+base); base=0; } } } } } }
int main(int c,char**a){ p=atoi(a[1]); m=(1ull<<p)-1; double lim=c>2?atof(a[2]):1e18, every=c>3?atof(a[3]):1e18; NT=c>4?atoi(a[4]):max(1u,thread::hardware_concurrency()); auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  { vector<int> w(p+1,0); function<void(int,int)> gen=[&](int t,int q){ if(t>p){ if(p%q==0){ if(w[1]&&w[p]) return; L x=0; for(int i=1;i<=p;i++) if(w[i]) x|=1ull<<(i-1); if(x) R.push_back({x,q}); } return; } int z=w[t-q]; for(int j=z;j<2;j++){ if(j&&t>1&&w[t-1]) continue; w[t]=j; gen(t+1,j==z?q:t); } w[t]=0; }; gen(1,1); }
  mt19937_64 g(1); shuffle(R.begin(),R.end(),g); vector<Acc> A(NT); vector<thread> th; for(int id=0;id<NT;id++) th.emplace_back(work,ref(A[id]));
  thread mon([&]{ double next=every; while(true){ { unique_lock<mutex> l(mq); if(done) break; } this_thread::sleep_for(chrono::milliseconds(500)); if(el()>lim){ stopNow=true; unique_lock<mutex> l(mq); done=true; cv.notify_all(); break; }
      if(el()>next){ uint64_t n=0; for(auto&x:A) n+=x.nodes; fprintf(stderr,"  %.0f s: tops started %zu of %zu, nodes %.4g, idle cores %d, nodes handed over %llu\n",el(),min((size_t)nx,R.size()),R.size(),(double)n,(int)waiting,(unsigned long long)donated.load()); next+=every; } } });
  for(auto&t:th) t.join(); mon.join();
  double T=1,nodes=0; map<int,double> H; int last=0; vector<pair<int,L>> F; for(auto&x:A){ for(int d=1;d<20000;d++) if(x.lev[d]){ T+=x.lev[d]; last=max(last,d);} for(auto&h:x.hit) H[h.first]+=h.second; F.insert(F.end(),x.found.begin(),x.found.end()); nodes+=x.nodes; }
  size_t doneTops=stopNow?min((size_t)nx,R.size()):R.size();
  printf("lap %d: tops %zu of %zu done%s, nodes %.4g, levels %d, T/2^p %.5g, expected cycles %.4g; true points by lap:",p,doneTops,R.size(),stopNow?" (STOPPED, partial)":"",nodes,last,T/pow(2,p),T/pow(2,p)/p); for(auto&h:H) printf(" %d:%.0f",h.first,h.second); puts(""); sort(F.begin(),F.end()); for(auto&f:F) printf("   new cycle point: rows %d, parity word %llx\n",f.first,(unsigned long long)f.second);
  fprintf(stderr,"  wall %.1f s on %d threads, nodes handed over %llu\n",el(),NT,(unsigned long long)donated.load()); }
