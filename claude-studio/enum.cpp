// Exhaustive search for automatic ranks (see autorank.py) by lazy enumeration.
//
// An automaton with at most n states and a sink reads binary digits from the low end,
// without the leading 1.  Bit weights are integers 0..K.  The leading-1 costs kappa(state)
// are arbitrary non-negative reals, handled exactly as a system of difference constraints.
// Tests: for every end rule (label e, marker m -> m') and every 1 <= u < U,
//     R_m(8u+7e) >= R_m'(9u+8e) + strict.
// Transitions and weights are chosen only when a test first needs them; a new state always
// takes the next unused number, so each automaton is visited once up to renaming.
// Output: every partial automaton that passes all tests ("CANDIDATE"), and node counts.
//
// usage: enum SYSTEM n K U mode threads [splitdepth]     mode = all | 0 | 1 | 2 (index of the strict rule)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;

const int MAXN = 12;
const int NEG = -1000000;
struct Rule { int e, mb, ma; };
static vector<Rule> rules;
static int n, K, U, nmark;
static int strictOf[8];
struct Test { int r; unsigned long long l, rr; };
static vector<Test> tests;

struct St {
    signed char t[2][MAXN];      // -1 unassigned, n = sink
    signed char w[2][MAXN];      // -1 unassigned
    signed char start[4];        // -1 unassigned
    int used;
    int D[MAXN + 1][MAXN + 1];   // kappa_i - kappa_j >= D[i][j]
};

static atomic<unsigned long long> nodes(0), cands(0);
static mutex outmx;
static vector<pair<St, int>> frontier;

static void printCand(const St& s) {
    lock_guard<mutex> g(outmx);
    printf("CANDIDATE used=%d start=", s.used);
    for (int m = 0; m < nmark; m++) printf("%d ", s.start[m]);
    for (int b = 0; b < 2; b++) { printf(" t%c=", "ab"[b]); for (int j = 0; j < s.used; j++) printf("%d,", s.t[b][j]); }
    for (int b = 0; b < 2; b++) { printf(" w%c=", "ab"[b]); for (int j = 0; j < s.used; j++) printf("%d,", s.w[b][j]); }
    printf(" kappa>=");
    for (int j = 0; j < s.used; j++) printf("%d,", s.D[j][n]);
    printf("\n"); fflush(stdout);
}

// walk: returns 0 ok (sum, end), 1 need start[m], 2 need w[b][s], 3 need t[b][s]
static inline int walk(const St& s, int m, unsigned long long v, int& sum, int& end, int& nb, int& ns) {
    if (s.start[m] < 0) { nb = m; return 1; }
    int st = s.start[m]; sum = 0;
    while (v > 1) {
        int b = v & 1; v >>= 1;
        if (s.w[b][st] < 0) { nb = b; ns = st; return 2; }
        if (s.t[b][st] < 0) { nb = b; ns = st; return 3; }
        sum += s.w[b][st];
        st = s.t[b][st];
        if (st == n) { end = n; return 0; }
    }
    end = st; return 0;
}

static bool addDiff(St& s, int a, int b, int c) {       // kappa_a - kappa_b >= c
    if (a == b) return c <= 0;
    if (s.D[a][b] >= c) return true;
    if (s.D[b][a] > NEG && s.D[b][a] + c > 0) return false;
    int N = n + 1;
    for (int i = 0; i < N; i++) {
        int ia = (i == a) ? 0 : s.D[i][a];
        if (ia <= NEG) continue;
        for (int j = 0; j < N; j++) {
            int bj = (j == b) ? 0 : s.D[b][j];
            if (bj <= NEG) continue;
            int v = ia + c + bj;
            if (i == j) { if (v > 0) return false; continue; }
            if (v > s.D[i][j]) s.D[i][j] = v;
        }
    }
    return true;
}

static void solve(St& s, size_t ti, int depth) {
    nodes.fetch_add(1, memory_order_relaxed);
    for (; ti < tests.size(); ti++) {
        const Test& T = tests[ti];
        const Rule& R = rules[T.r];
        int sl, el, sr, er, nb = 0, ns = 0;
        int need = walk(s, R.mb, T.l, sl, el, nb, ns);
        if (!need) need = walk(s, R.ma, T.rr, sr, er, nb, ns);
        if (need) {
            if (depth == 0) { lock_guard<mutex> g(outmx); frontier.push_back({s, (int)ti}); return; }
            int nd = depth > 0 ? depth - 1 : -1;
            if (need == 1) {
                for (int q = 0; q <= s.used && q < n; q++) {
                    St c = s; c.start[nb] = q; if (q == s.used) c.used++;
                    solve(c, ti, nd);
                }
            } else if (need == 2) {
                for (int x = 0; x <= K; x++) { St c = s; c.w[nb][ns] = x; solve(c, ti, nd); }
            } else {
                { St c = s; c.t[nb][ns] = n; solve(c, ti, nd); }
                for (int q = 0; q <= s.used && q < n; q++) {
                    St c = s; c.t[nb][ns] = q; if (q == s.used) c.used++;
                    solve(c, ti, nd);
                }
            }
            return;
        }
        // sl + kappa[el] >= sr + kappa[er] + strict
        if (!addDiff(s, el, er, sr - sl + strictOf[T.r])) return;
    }
    cands.fetch_add(1);
    printCand(s);
}

int main(int argc, char** argv) {
    string sys = argv[1]; n = atoi(argv[2]); K = atoi(argv[3]); U = atoi(argv[4]);
    string mode = argv[5]; int threads = atoi(argv[6]); int split = argc > 7 ? atoi(argv[7]) : 8;
    if (sys == "ALT") { rules = {{0, 0, 1}, {1, 1, 0}}; nmark = 2; }
    else if (sys == "AP") { rules = {{0, 0, 0}, {1, 0, 0}}; nmark = 1; }
    else if (sys == "NO11") { rules = {{0, 0, 0}, {0, 1, 0}, {1, 0, 1}}; nmark = 2; }
    else if (sys == "P001") { rules = {{0, 0, 1}, {0, 1, 2}, {1, 2, 0}}; nmark = 3; }
    else if (sys == "P011") { rules = {{0, 0, 1}, {1, 1, 2}, {1, 2, 0}}; nmark = 3; }
    else if (sys == "ONLY0") { rules = {{0, 0, 0}}; nmark = 1; }
    else if (sys == "ONLY1") { rules = {{1, 0, 0}}; nmark = 1; }
    else return 2;
    for (size_t r = 0; r < rules.size(); r++) strictOf[r] = (mode == "all") || (atoi(mode.c_str()) == (int)r);
    for (int u = 1; u < U; u++)
        for (size_t r = 0; r < rules.size(); r++)
            tests.push_back({(int)r, 8ULL * u + 7 * rules[r].e, 9ULL * u + 8 * rules[r].e});
    St s; memset(s.t, -1, sizeof s.t); memset(s.w, -1, sizeof s.w); memset(s.start, -1, sizeof s.start);
    s.start[0] = 0; s.used = 1;
    for (int i = 0; i <= n; i++) for (int j = 0; j <= n; j++) s.D[i][j] = NEG;
    for (int i = 0; i < n; i++) s.D[i][n] = 0;            // kappa_i >= 0 = kappa_sink
    solve(s, 0, split);
    fprintf(stderr, "frontier %zu\n", frontier.size());
    atomic<size_t> next(0);
    vector<thread> pool;
    for (int t = 0; t < threads; t++) pool.emplace_back([&] {
        for (;;) { size_t i = next.fetch_add(1); if (i >= frontier.size()) break; St c = frontier[i].first; solve(c, frontier[i].second, -1); }
    });
    for (auto& th : pool) th.join();
    printf("DONE system=%s n=%d K=%d U=%d mode=%s nodes=%llu candidates=%llu\n", sys.c_str(), n, K, U, mode.c_str(),
           (unsigned long long)nodes.load(), (unsigned long long)cands.load());
    return 0;
}
