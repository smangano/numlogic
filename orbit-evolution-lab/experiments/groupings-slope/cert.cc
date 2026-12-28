// Independent checks for a regenerated product and partition. No hash table,
// search, scoring, or language input. All indices use the generated BFS order.
#include <algorithm>
#include <array>
#include <vector>
using std::vector;
using std::array;

namespace {
struct State {
    int q, u, v, t;
    bool operator==(State x) const {
        return q==x.q && u==x.u && v==x.v && t==x.t;
    }
};

// A closed simulation from the root covers every finite input. First-visit
// numbering proves every row reachable, hence each reported edge is genuine.
int graph(int code, int n, const int *table, int groups, int count, const int *raw,
          int *present) {
    if (n<1 || count<1 || groups<1 || groups>1024) return -1;
    int rule[6];
    for (int& v:rule) { v=code%6; code/=6; }
    vector<State> keys(count);
    keys[0]={-1,0,0,0};
    int found=1, edges=0;
    auto push = [&](State k, int b) {
        k.u = table[3*k.u+b];
        const int e = rule[2*std::max(0,k.q)+b];
        if (k.q >= 0) {
            k.v = table[3*k.v+(e%2)];
            if (e%2) k.t = k.v;
        }
        k.q = e/2;
        return k;
    };
    for (int i=0; i<count; ++i) {
        if (i>=found) return -2;
        State k=keys[i];
        for (int b=0; b<2; ++b) {
            const int j=raw[3*i+b];
            if (j<0 || j>found || j>=count) return -3;
            State s=push(k,b);
            if (j==found) keys[found++]=s;
            if (!(keys[j]==s)) return -4;
        }
        int a=table[3*k.u+2];
        if (a<0) {
            if (raw[3*i+2]!=-1) return -5;
            continue;
        }
        int b=table[3*push(push(k,0),0).t+2];
        if (a>=groups || b<0 || b>=groups || raw[3*i+2]!=1024*a+b) return -6;
        int &cell=present[a*groups+b];
        if (!cell) { ++edges; cell=1; }
    }
    return edges;
}

// The proposed child must be a quotient of the exact labeled parent product.
// Surjectivity of the label correspondence is checked in first-witness order.
int refinement(int count, const int *raw, int groups, const int *moves, int s, int d,
               int n, const int *child, const int *labels) {
    if (groups<1 || groups>=1024 || n<1 || count<1) return -1;
    vector<int> dest(count,-1);
    dest[0]=0;
    vector<int> ids(groups*2,-1);
    int next=0;
    for (int i=0; i<count; ++i) {
        const int u=dest[i];
        if (u<0 || u>=n) return -2;
        for (int b=0; b<2; ++b) {
            int j=raw[3*i+b];
            if (j<0 || j>=count) return -3;
            if (dest[j]==-1) dest[j]=child[3*u+b];
            if (dest[j]!=child[3*u+b]) return -4;
        }
        int pair=raw[3*i+2], expected=-1;
        if (pair>=0) {
            int src=pair/1024;
            if (src>=groups) return -5;
            int key=2*src+int(pair==1024*s+d);
            if (ids[key]<0) ids[key]=next++;
            expected=ids[key];
            if (expected>groups || labels[expected]!=moves[src]) return -6;
        }
        if (child[3*u+2]!=expected) return -7;
    }
    return next==groups+1 ? 1 : -8;
}
}

extern "C" int validate(int code,int n,const int *table,int groups,int count,
                        const int *raw,int *present) {
    try { return graph(code,n,table,groups,count,raw,present); }
    catch (...) { return -100; }
}

extern "C" int refines(int count,const int *raw,int groups,const int *moves,int s,int d,
                       int n,const int *child,const int *labels) {
    try { return refinement(count,raw,groups,moves,s,d,n,child,labels); }
    catch (...) { return -100; }
}
