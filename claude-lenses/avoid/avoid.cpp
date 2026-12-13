// Exact census of the seeds below 2^LMAX whose Collatz trajectory (original map
// C: n -> n/2, 3n+1) avoids a set F of residues mod 2^MB for a long time.
//
// Method.  Walk the binary tree of residue classes n = r + 2^L m.  On a class the
// current iterate is 3^a 2^e m + beta, so its residue mod 2^MB is known while
// e >= MB.  A class whose iterate lands in F is dropped (every member dies
// there).  When e < MB the class is split on the next bit of n.  At L = LMAX the
// class has the single member r < 2^LMAX (m = 0), which is then iterated exactly.
// So every seed below 2^LMAX that is not dropped in the class phase is found,
// and the work is the number of surviving classes, not 2^LMAX.
//
// Death time t of a seed: the least t with C^t(n) in F.  The histogram is
// complete for t >= maxLeafSteps (printed).  Seeds that reach 1, 2 or 4 before
// meeting F are counted as converged.  Iterates above 2^125 are counted as
// overflow and reported, never silently dropped.
//
// Build: g++ -O3 -fopenmp -o avoid avoid.cpp
// Run:   ./avoid MB FMASK LMAX [SPLIT=22] [TOP=40]
//        FMASK is a bit mask of forbidden residues, e.g. 5 mod 8 -> MB=3 FMASK=32
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <omp.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;

static int MB, LMAX, SPLIT, TOP;
static u64 FMASK;
static const int TMAX = 4096;
static const u128 BIG = (u128)1 << 125;

struct State { u128 r, a3, beta; int L, e, steps; };
struct Rec { int t; u128 seed; int maxbits; };
struct Acc {
    std::vector<u64> hist; std::vector<u128> minseed; std::vector<Rec> top;
    u64 leaves = 0, converged = 0, overflow = 0, classOverflow = 0, nodes = 0;
    int minLeaf = 1 << 30, maxLeaf = 0;
    Acc() : hist(TMAX, 0), minseed(TMAX, ~(u128)0) {}
    void addTop(const Rec& x) {
        top.push_back(x);
        if ((int)top.size() > 4 * TOP) trim();
    }
    void trim() {
        std::sort(top.begin(), top.end(), [](const Rec& a, const Rec& b) {
            return a.t != b.t ? a.t > b.t : a.seed < b.seed; });
        if ((int)top.size() > TOP) top.resize(TOP);
    }
};

static inline bool forbidden(u128 v) { return (FMASK >> (u64)(v & ((1u << MB) - 1))) & 1; }
static inline int bits(u128 v) { int b = 0; while (v) { ++b; v >>= 1; } return b; }

// Advance the class while its residue is determined.  Returns false if dead.
static inline bool advance(State& s, Acc& A, bool& ovf) {
    while (s.e >= MB) {
        if (forbidden(s.beta)) return false;
        if (s.beta & 1) {
            if (s.a3 > BIG / 4 || s.beta > BIG / 4) { ovf = true; return false; }
            s.beta = 3 * s.beta + 1; s.a3 *= 3;
        } else { s.beta >>= 1; --s.e; }
        ++s.steps;
    }
    return true;
}

static void leaf(const State& s, Acc& A) {
    ++A.leaves;
    if (s.steps < A.minLeaf) A.minLeaf = s.steps;
    if (s.steps > A.maxLeaf) A.maxLeaf = s.steps;
    u128 cur = s.beta, mx = cur; int t = s.steps;
    if (cur == 0) return;                         // the seed 0
    for (;;) {
        if (cur == 1 || cur == 2 || cur == 4) { ++A.converged; return; }
        if (forbidden(cur)) break;
        if (cur & 1) {
            if (cur > BIG / 4) { ++A.overflow; A.addTop({-t, s.r, bits(cur)}); return; }
            cur = 3 * cur + 1; if (cur > mx) mx = cur;
        } else cur >>= 1;
        ++t;
        if (t >= TMAX - 1) { ++A.overflow; A.addTop({-t, s.r, bits(mx)}); return; }
    }
    ++A.hist[t];
    if (s.r < A.minseed[t]) A.minseed[t] = s.r;
    A.addTop({t, s.r, bits(mx)});
}

static void dfs(State s, Acc& A, int stopL, std::vector<State>* out) {
    ++A.nodes;
    bool ovf = false;
    if (!advance(s, A, ovf)) { if (ovf) ++A.classOverflow; return; }
    if (s.L == LMAX) { leaf(s, A); return; }
    if (s.L == stopL && out) { out->push_back(s); return; }
    for (int b = 0; b < 2; ++b) {
        State c = s;
        if (b) { c.beta += c.a3 << c.e; c.r += (u128)1 << c.L; }
        ++c.e; ++c.L;
        dfs(c, A, stopL, out);
    }
}

static void pr(u128 v) { char buf[64]; int i = 63; buf[i] = 0; if (!v) buf[--i] = '0';
    while (v) { buf[--i] = '0' + (int)(v % 10); v /= 10; } fputs(buf + i, stdout); }

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "usage: avoid MB FMASK LMAX [SPLIT] [TOP]\n"); return 2; }
    MB = atoi(argv[1]); FMASK = strtoull(argv[2], 0, 10); LMAX = atoi(argv[3]);
    SPLIT = argc > 4 ? atoi(argv[4]) : 22; TOP = argc > 5 ? atoi(argv[5]) : 40;
    if (SPLIT > LMAX) SPLIT = LMAX;
    std::vector<State> roots; Acc pre;
    State s0; s0.r = 0; s0.a3 = 1; s0.beta = 0; s0.L = 0; s0.e = 0; s0.steps = 0;
    dfs(s0, pre, SPLIT, &roots);
    int nt = omp_get_max_threads();
    std::vector<Acc> accs(nt);
    #pragma omp parallel for schedule(dynamic, 1)
    for (long i = 0; i < (long)roots.size(); ++i) {
        Acc& A = accs[omp_get_thread_num()];
        State s = roots[i];
        if (s.L == LMAX) { leaf(s, A); continue; }
        for (int b = 0; b < 2; ++b) {
            State c = s;
            if (b) { c.beta += c.a3 << c.e; c.r += (u128)1 << c.L; }
            ++c.e; ++c.L;
            dfs(c, A, -1, 0);
        }
    }
    Acc T = pre;
    for (auto& A : accs) {
        for (int t = 0; t < TMAX; ++t) { T.hist[t] += A.hist[t]; if (A.minseed[t] < T.minseed[t]) T.minseed[t] = A.minseed[t]; }
        T.leaves += A.leaves; T.converged += A.converged; T.overflow += A.overflow;
        T.classOverflow += A.classOverflow; T.nodes += A.nodes;
        T.minLeaf = std::min(T.minLeaf, A.minLeaf); T.maxLeaf = std::max(T.maxLeaf, A.maxLeaf);
        for (auto& x : A.top) T.top.push_back(x);
    }
    T.trim();
    printf("# MB=%d FMASK=%llu LMAX=%d threads=%d roots=%zu\n", MB, (unsigned long long)FMASK, LMAX, nt, roots.size());
    printf("# nodes=%llu leaves=%llu converged=%llu overflow=%llu classOverflow=%llu minLeafSteps=%d maxLeafSteps=%d\n",
           (unsigned long long)T.nodes, (unsigned long long)T.leaves, (unsigned long long)T.converged,
           (unsigned long long)T.overflow, (unsigned long long)T.classOverflow, T.minLeaf, T.maxLeaf);
    printf("# t count min_seed_dying_at_t\n");
    for (int t = 0; t < TMAX; ++t) if (T.hist[t]) {
        printf("H %d %llu ", t, (unsigned long long)T.hist[t]); pr(T.minseed[t]); printf("\n"); }
    printf("# longest survivors: t seed bits_of_max   (t < 0: overflow or step cap at |t|)\n");
    for (auto& x : T.top) { printf("R %d ", x.t); pr(x.seed); printf(" %d\n", x.maxbits); }
    return 0;
}
