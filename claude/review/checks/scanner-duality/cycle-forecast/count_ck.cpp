// count_ck.cpp = count.cpp plus saving INSIDE a chunk: when the time limit stops a chunk, its tallies and every unfinished piece are written to
// partial-<p>-<chunk>-<chunks>.bin and the next run with the same arguments continues from there (same binary and machine: the top order must match).
// count.cpp with work sharing, bounded memory and saved progress: the exact census of lap p, same output line.
// The tops (necklaces of the highest row) are shuffled and cut into chunks. Each finished chunk is appended to a
// progress file, and a rerun with the same file skips the chunks already there, so a stop loses at most one chunk.
// A cycle point of full lap is printed to stderr the moment it is found. Tops whose work exceeds a threshold are
// named at the end of their chunk (the count is a lower bound: pieces handed between cores under 2^20 nodes are not tallied).
// When cores fall idle, a busy core hands them the shallowest unexplored nodes of its branch.
// A row with more than 16 free cells below it gets its children built one cell at a time, so memory stays small.
// Usage: count p [seconds limit] [progress interval in seconds] [threads, default all cores] [chunks, default 64] [progress file, default progress-<p>.txt]
// Build: g++ -O3 -march=native -pthread -o count count.cpp   (on a Mac: clang++ -O3 -std=c++17 -pthread -o count count.cpp)
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
#include <condition_variable>
using namespace std; typedef uint64_t L; int p; L m;
static inline L rot(L x,int g){return g?(((x>>g)|(x<<(p-g)))&m):x;}
static int lapOf(L x){ for(int g=1;g<=p;g++) if(p%g==0&&rot(x,g)==x) return g; return p; }
struct N{L u,v,rem,nn; int d,orb,kind; uint32_t tp;}; // kind 0: a row pair (u lower, v upper). kind 1: a child under construction: u = bits chosen so far, v = parent row, rem = free cells still to decide. tp = index of its top
struct alignas(128) Acc{ vector<double> lev=vector<double>(20000,0); map<int,double> hit; vector<pair<int,L>> found; map<uint32_t,uint64_t> heavy; atomic<uint64_t> nodes{0}; };
static vector<pair<L,int>> R; static atomic<size_t> nx(0); static size_t hiIdx=0; static mutex mq,mp; static condition_variable cv; static deque<N> Q; static atomic<int> waiting(0); static bool done=false; static atomic<bool> stopNow(false); static int NT=4; static atomic<uint64_t> donated(0);
static const uint64_t SEG=1ull<<20;
static vector<N> saved; static mutex msave; // unfinished pieces of a stopped chunk
static void work(Acc&A){ vector<N> st; size_t base=0; uint64_t tick=0,local=0; uint32_t cur=~0u; uint64_t seg=0;
  auto close=[&]{ if(seg>=SEG) A.heavy[cur]+=seg; seg=0; };
  struct Flush{Acc&A;uint64_t&n;~Flush(){A.nodes+=n;}} fl{A,local};
  for(;;){
    if(st.size()==base){ st.clear(); base=0; size_t i=nx++;
      if(i<hiIdx) st.push_back({R[i].first,0,0,0,1,R[i].second,0,(uint32_t)i});
      else { unique_lock<mutex> l(mq); waiting++; while(Q.empty()&&!done){ if(waiting==NT){ done=true; cv.notify_all(); break; } cv.wait(l); }
        if(Q.empty()){ close(); return; } waiting--; st.push_back(Q.front()); Q.pop_front(); } }
    while(st.size()>base){ N q=st.back(); st.pop_back(); L w0,pu,rem,nn; int dd=q.d;
      if(q.tp!=cur){ close(); cur=q.tp; }
      if(q.kind==0){ A.lev[q.d]+=q.orb; local++; seg++; L u=q.u;
        if(rot(u,1)==q.v){ int g=lapOf(u); A.hit[g]+=q.orb; if(g==p){ A.found.push_back({q.d,u}); lock_guard<mutex> l(mp); fprintf(stderr,"   new cycle point (found now): rows %d, parity word %llx\n",q.d,(unsigned long long)u); fflush(stderr); } }
        L s=rot(u,1)^q.v,one=rot(s,p-1),need=one|(s&~u),zero=rot(~s&m&u,p-1); bool ok=!(need&zero); nn=~s&~u&m; ok=ok&&!(nn&need&rot(need,1));
        if(ok){ L fr=m&~need&~zero; fr&=~(nn&rot(need,1)); fr&=~rot(nn&need,p-1); w0=need; pu=u; rem=fr; dd=q.d+1; } else rem=~0ull; }
      else { w0=q.u; pu=q.v; rem=q.rem; nn=q.nn; }
      if(rem!=~0ull){
        if(__builtin_popcountll(rem)<=16){ size_t b=st.size(); st.push_back({w0,pu,0,0,dd,q.orb,0,q.tp}); for(L x=rem;x;x&=x-1){ int t=__builtin_ctzll(x),pr=(t+p-1)%p,ne=(t+1)%p; size_t e=st.size(); for(size_t k=b;k<e;k++){ L w=st[k].u; if(((nn>>pr&1)&&(w>>pr&1))||((nn>>t&1)&&(w>>ne&1))) continue; st.push_back({w|(1ull<<t),pu,0,0,dd,q.orb,0,q.tp}); } } }
        else { int t=__builtin_ctzll(rem),pr=(t+p-1)%p,ne=(t+1)%p; L r2=rem&(rem-1); st.push_back({w0,pu,r2,nn,dd,q.orb,1,q.tp}); if(!(((nn>>pr&1)&&(w0>>pr&1))||((nn>>t&1)&&(w0>>ne&1)))) st.push_back({w0|(1ull<<t),pu,r2,nn,dd,q.orb,1,q.tp}); } }
      if((++tick&65535)==0){ A.nodes.fetch_add(local,memory_order_relaxed); local=0; if(stopNow){ close(); lock_guard<mutex> l(msave); saved.insert(saved.end(),st.begin()+base,st.end()); return; } size_t have=st.size()-base; if(waiting.load(memory_order_relaxed)>0&&have>=2){ size_t k=have/2; { lock_guard<mutex> l(mq); for(size_t j=0;j<k;j++) Q.push_back(st[base+j]); donated+=k; } base+=k; cv.notify_all(); if(base>4096&&base*2>st.size()){ st.erase(st.begin(),st.begin()+base); base=0; } } } } } }
struct Chunk{ double T=0,nodes=0; int last=0; map<int,double> H; vector<pair<int,L>> F; vector<pair<L,uint64_t>> heavy; };
int main(int c,char**a){ p=atoi(a[1]); m=(1ull<<p)-1; double lim=c>2?atof(a[2]):1e18, every=c>3?atof(a[3]):1e18; NT=c>4&&atoi(a[4])>0?atoi(a[4]):max(1u,thread::hardware_concurrency()); int K=c>5?atoi(a[5]):64; string pf=c>6?a[6]:"progress-"+to_string(p)+".txt";
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  { vector<int> w(p+1,0); function<void(int,int)> gen=[&](int t,int q){ if(t>p){ if(p%q==0){ if(w[1]&&w[p]) return; L x=0; for(int i=1;i<=p;i++) if(w[i]) x|=1ull<<(i-1); if(x) R.push_back({x,q}); } return; } int z=w[t-q]; for(int j=z;j<2;j++){ if(j&&t>1&&w[t-1]) continue; w[t]=j; gen(t+1,j==z?q:t); } w[t]=0; }; gen(1,1); }
  mt19937_64 g(1); shuffle(R.begin(),R.end(),g);
  if(getenv("TOPS")){ // optional: only these tops (hex words, comma separated), for measuring single tops; the totals are then partial
    vector<pair<L,int>> S; string t=getenv("TOPS"); stringstream ss(t); string w; while(getline(ss,w,',')){ L x=stoull(w,0,16); for(auto&r:R){ bool hitr=false; for(int k=0;k<p;k++) if(rot(x,k)==r.first){ hitr=true; break; } if(hitr){ S.push_back(r); break; } } } R=S; fprintf(stderr,"  only %zu chosen tops\n",R.size()); }
  map<int,Chunk> D; // chunks already in the progress file
  { ifstream in(pf); string line; while(getline(in,line)){ istringstream s(line); string w; int P,i,k; if(!(s>>w>>P>>i>>k)||w!="chunk"||P!=p||k!=K) continue; Chunk C; s>>C.T>>C.nodes>>C.last>>w; while(s>>w&&w!="|"){ auto j=w.find(':'); C.H[stoi(w.substr(0,j))]=stod(w.substr(j+1)); } while(s>>w&&w!="|"){ auto j=w.find(':'); C.F.push_back({stoi(w.substr(0,j)),stoull(w.substr(j+1),0,16)}); } while(s>>w){ auto j=w.find(':'); C.heavy.push_back({stoull(w.substr(0,j),0,16),stoull(w.substr(j+1))}); } D[i]=C; } }
  if(!D.empty()) fprintf(stderr,"  resuming: %zu of %d chunks already in %s\n",D.size(),K,pf.c_str());
  size_t n=R.size();
  for(int ci=0;ci<K&&!stopNow;ci++){ if(D.count(ci)) continue; size_t lo=n*ci/K, hi=n*(ci+1)/K; double c0=el();
    nx=lo; hiIdx=hi; done=false; waiting=0; Q.clear(); saved.clear(); vector<Acc> A(NT+1); Acc&A0=A[NT]; // A0: tallies of earlier, stopped runs of this chunk
    string pp="partial-"+to_string(p)+"-"+to_string(ci)+"-"+to_string(K)+".bin"; uint64_t sig=n; for(size_t i=0;i<n;i+=max<size_t>(1,n/1000)) sig=sig*1000003+R[i].first;
    { FILE*f=fopen(pp.c_str(),"rb"); if(f){ uint64_t h[6]; bool ok=fread(h,8,6,f)==6&&h[0]==sig&&h[1]>=lo&&h[1]<=hi; if(ok){ vector<double> lv(20000); ok=fread(lv.data(),8,20000,f)==20000; A0.lev=lv; A0.nodes=h[2];
          for(uint64_t i=0;ok&&i<h[3];i++){ int64_t g; double v; ok=fread(&g,8,1,f)==1&&fread(&v,8,1,f)==1; A0.hit[(int)g]=v; }
          for(uint64_t i=0;ok&&i<h[4];i++){ int64_t d; L u; ok=fread(&d,8,1,f)==1&&fread(&u,8,1,f)==1; A0.found.push_back({(int)d,u}); }
          uint64_t nh=0; ok=ok&&fread(&nh,8,1,f)==1; for(uint64_t i=0;ok&&i<nh;i++){ uint64_t k,v; ok=fread(&k,8,1,f)==1&&fread(&v,8,1,f)==1; A0.heavy[(uint32_t)k]=v; }
          vector<N> q(h[5]); ok=ok&&(h[5]==0||fread(q.data(),sizeof(N),h[5],f)==h[5]); if(ok){ nx=h[1]; for(auto&x:q) Q.push_back(x); fprintf(stderr,"  resuming inside chunk %d: %.4g nodes done, %zu pieces pending, tops started %zu of %zu\n",ci+1,(double)h[2],q.size(),(size_t)h[1]-lo,hi-lo); } }
        if(!ok){ fprintf(stderr,"  %s does not fit this run and is ignored\n",pp.c_str()); A0.lev.assign(20000,0); A0.hit.clear(); A0.found.clear(); A0.heavy.clear(); A0.nodes=0; Q.clear(); nx=lo; } fclose(f); } } vector<thread> th; for(int id=0;id<NT;id++) th.emplace_back(work,ref(A[id]));
    thread mon([&]{ double next=every*(1+floor(el()/every)); while(true){ { unique_lock<mutex> l(mq); if(cv.wait_for(l,chrono::milliseconds(500),[]{return done;})) break; } if(el()>lim){ stopNow=true; unique_lock<mutex> l(mq); done=true; cv.notify_all(); break; }
        if(el()>next){ uint64_t s=0; for(auto&x:A) s+=x.nodes; fprintf(stderr,"  %.0f s: chunk %d of %d, tops started %zu of %zu in it, nodes in it %.4g, idle cores %d, nodes handed over %llu\n",el(),ci+1,K,min((size_t)nx,hi)-lo,hi-lo,(double)s,(int)waiting,(unsigned long long)donated.load()); next+=every; } } });
    for(auto&t:th) t.join(); mon.join();
    if(stopNow){ Acc S; uint64_t nd=0; for(auto&x:A){ for(int d=1;d<20000;d++) S.lev[d]+=x.lev[d]; for(auto&h:x.hit) S.hit[h.first]+=h.second; S.found.insert(S.found.end(),x.found.begin(),x.found.end()); for(auto&h:x.heavy) S.heavy[h.first]+=h.second; nd+=x.nodes; }
      for(auto&x:Q) saved.push_back(x); string tmp=pp+".tmp"; FILE*f=fopen(tmp.c_str(),"wb"); uint64_t h[6]={sig,min((uint64_t)nx.load(),(uint64_t)hi),nd,S.hit.size(),S.found.size(),saved.size()}; fwrite(h,8,6,f); fwrite(S.lev.data(),8,20000,f);
      for(auto&x:S.hit){ int64_t g=x.first; fwrite(&g,8,1,f); fwrite(&x.second,8,1,f); } for(auto&x:S.found){ int64_t d=x.first; fwrite(&d,8,1,f); fwrite(&x.second,8,1,f); } uint64_t nh=S.heavy.size(); fwrite(&nh,8,1,f); for(auto&x:S.heavy){ uint64_t k=x.first,v=x.second; fwrite(&k,8,1,f); fwrite(&v,8,1,f); }
      if(!saved.empty()) fwrite(saved.data(),sizeof(N),saved.size(),f); fflush(f); fsync(fileno(f)); fclose(f); rename(tmp.c_str(),pp.c_str()); fprintf(stderr,"  stopped inside chunk %d: saved %.4g nodes of work and %zu pending pieces to %s\n",ci+1,(double)nd,saved.size(),pp.c_str()); break; }
    Chunk C; map<uint32_t,uint64_t> hv; for(auto&x:A){ for(int d=1;d<20000;d++) if(x.lev[d]){ C.T+=x.lev[d]; C.last=max(C.last,d);} for(auto&h:x.hit) C.H[h.first]+=h.second; C.F.insert(C.F.end(),x.found.begin(),x.found.end()); C.nodes+=x.nodes; for(auto&h:x.heavy) hv[h.first]+=h.second; }
    for(auto&h:hv) if(h.second>=(1ull<<30)) C.heavy.push_back({R[h.first].first,h.second});
    sort(C.heavy.begin(),C.heavy.end(),[](auto&x,auto&y){return x.second>y.second;});
    { FILE*f=fopen(pf.c_str(),"a"); fprintf(f,"chunk %d %d %d %.0f %.0f %d |",p,ci,K,C.T,C.nodes,C.last); for(auto&h:C.H) fprintf(f," %d:%.0f",h.first,h.second); fprintf(f," |"); for(auto&x:C.F) fprintf(f," %d:%llx",x.first,(unsigned long long)x.second); fprintf(f," |"); for(auto&x:C.heavy) fprintf(f," %llx:%llu",(unsigned long long)x.first,(unsigned long long)x.second); fprintf(f,"\n"); fflush(f); fsync(fileno(f)); fclose(f); remove(pp.c_str()); }
    if(every<1e17) fprintf(stderr,"  chunk %d of %d done in %.0f s, nodes %.4g, heaviest top %.4g nodes\n",ci+1,K,el()-c0,C.nodes,C.heavy.empty()?0.0:(double)C.heavy[0].second);
    D[ci]=C; }
  double T=1,nodes=0; map<int,double> H; int last=0; vector<pair<int,L>> F; vector<pair<L,uint64_t>> HV;
  for(auto&d:D){ T+=d.second.T; nodes+=d.second.nodes; last=max(last,d.second.last); for(auto&h:d.second.H) H[h.first]+=h.second; F.insert(F.end(),d.second.F.begin(),d.second.F.end()); HV.insert(HV.end(),d.second.heavy.begin(),d.second.heavy.end()); }
  bool part=(int)D.size()<K;
  if(part) printf("lap %d: chunks %zu of %d done (STOPPED, partial), nodes %.4g, levels %d, T/2^p %.5g so far; true points by lap so far:",p,D.size(),K,nodes,last,T/pow(2,p));
  else printf("lap %d: tops %zu of %zu done, nodes %.4g, levels %d, T/2^p %.5g, expected cycles %.4g; true points by lap:",p,n,n,nodes,last,T/pow(2,p),T/pow(2,p)/p);
  for(auto&h:H) printf(" %d:%.0f",h.first,h.second); puts(""); sort(F.begin(),F.end()); for(auto&f:F) printf("   new cycle point: rows %d, parity word %llx\n",f.first,(unsigned long long)f.second);
  sort(HV.begin(),HV.end(),[](auto&x,auto&y){return x.second>y.second;}); for(size_t i=0;i<HV.size()&&i<20;i++) fprintf(stderr,"   heavy top %llx (lap %d): at least %.4g nodes\n",(unsigned long long)HV[i].first,lapOf(HV[i].first),(double)HV[i].second);
  fprintf(stderr,"  wall %.1f s on %d threads, nodes handed over %llu\n",el(),NT,(unsigned long long)donated.load()); }
