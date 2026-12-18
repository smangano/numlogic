// Exact minimal seeds for aligned pairs: least w >= 1 such that w -> ceil(9w/8) stays in {0,7} mod 8 for n steps.
//
// For each of the 2^k label words of length k there is exactly one integer in [0, 8^k) that follows it.
// Every integer below 8^k with at least k valid steps is one of these.  So a scan of all 2^k of them,
// each then simulated until it leaves {0,7} mod 8, gives the exact minimum for every n >= k whose
// minimum is below 8^k.
//
// usage: minseed k threads checkpoint_file [split]
// The scan is cut into 2^split tasks; finished tasks are appended to the checkpoint and skipped on restart.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;
typedef uint64_t u64;
struct U { u64 l[3]; };
static inline U add(U a, U b) { U r; unsigned __int128 c = 0; for (int i = 0; i < 3; i++) { c += (unsigned __int128)a.l[i] + b.l[i]; r.l[i] = (u64)c; c >>= 64; } return r; }
static inline U muls(U a, u64 m) { U r; unsigned __int128 c = 0; for (int i = 0; i < 3; i++) { c += (unsigned __int128)a.l[i] * m; r.l[i] = (u64)c; c >>= 64; } return r; }
static inline U adds(U a, u64 m) { U b = {{m, 0, 0}}; return add(a, b); }
static inline U shr3(U a) { U r; r.l[0] = (a.l[0] >> 3) | (a.l[1] << 61); r.l[1] = (a.l[1] >> 3) | (a.l[2] << 61); r.l[2] = a.l[2] >> 3; return r; }
static inline bool lt(const U& a, const U& b) { for (int i = 2; i >= 0; i--) if (a.l[i] != b.l[i]) return a.l[i] < b.l[i]; return false; }
static inline bool iszero(const U& a) { return !(a.l[0] | a.l[1] | a.l[2]); }

const int MAXL = 160;
static int K;
static U p8[64], p9[64];
struct Best { U v[MAXL + 1]; };
static void initBest(Best& b) { for (int i = 0; i <= MAXL; i++) b.v[i].l[0] = b.v[i].l[1] = b.v[i].l[2] = ~0ULL; }

static void leaf(U start, U end, Best& best) {
    if (iszero(start)) return;
    int L = K;
    for (;;) {
        unsigned r = end.l[0] & 7;
        if (r != 0 && r != 7) break;
        end = shr3(adds(muls(end, 9), r == 7));
        if (++L >= MAXL) break;
    }
    for (int n = L; n >= K; n--) { if (lt(start, best.v[n])) best.v[n] = start; else break; }
}
static void dfs(int depth, U start, U end, int stop, Best& best, vector<pair<U, U>>* out) {
    if (depth == stop) { if (out) out->push_back({start, end}); else leaf(start, end, best); return; }
    for (unsigned bit = 0; bit < 2; bit++) {
        unsigned digit = (unsigned)((0 - end.l[0] - bit) & 7);      // 9^depth = 1 mod 8
        U e = shr3(adds(muls(add(end, muls(p9[depth], digit)), 9), bit));
        dfs(depth + 1, add(start, muls(p8[depth], digit)), e, stop, best, out);
    }
}
int main(int argc, char** argv) {
    K = atoi(argv[1]); int threads = atoi(argv[2]); const char* ck = argv[3]; int split = argc > 4 ? atoi(argv[4]) : 16;
    if (split > K) split = K;
    p8[0] = p9[0] = {{1, 0, 0}};
    for (int i = 1; i < 64; i++) { p8[i] = muls(p8[i - 1], 8); p9[i] = muls(p9[i - 1], 9); }
    Best dummy; vector<pair<U, U>> tasks;
    dfs(0, {{0, 0, 0}}, {{0, 0, 0}}, split, dummy, &tasks);
    vector<char> done(tasks.size(), 0);
    Best global; initBest(global);
    if (FILE* f = fopen(ck, "r")) {
        char line[256]; size_t id; int n; U v;
        while (fgets(line, sizeof line, f)) {
            if (sscanf(line, "T %zu", &id) == 1) { if (id < done.size()) done[id] = 1; }
            else if (sscanf(line, "B %d %llx %llx %llx", &n, (unsigned long long*)&v.l[2], (unsigned long long*)&v.l[1], (unsigned long long*)&v.l[0]) == 4) { if (lt(v, global.v[n])) global.v[n] = v; }
        }
        fclose(f);
    }
    FILE* out = fopen(ck, "a");
    mutex mx; atomic<size_t> next(0);
    vector<thread> pool;
    for (int t = 0; t < threads; t++) pool.emplace_back([&] {
        for (;;) {
            size_t i = next.fetch_add(1); if (i >= tasks.size()) break; if (done[i]) continue;
            Best b; initBest(b);
            dfs(split, tasks[i].first, tasks[i].second, K, b, nullptr);
            lock_guard<mutex> g(mx);
            // a task's records are written before its T line, so a torn write only repeats the task
            for (int n = K; n <= MAXL; n++) if (lt(b.v[n], global.v[n])) {
                global.v[n] = b.v[n];
                fprintf(out, "B %d %llx %llx %llx\n", n, (unsigned long long)b.v[n].l[2], (unsigned long long)b.v[n].l[1], (unsigned long long)b.v[n].l[0]);
            }
            fprintf(out, "T %zu\n", i); fflush(out);
        }
    });
    for (auto& th : pool) th.join();
    for (int n = K; n <= MAXL; n++) if (~global.v[n].l[2])
        printf("%d %016llx%016llx%016llx %s\n", n, (unsigned long long)global.v[n].l[2], (unsigned long long)global.v[n].l[1], (unsigned long long)global.v[n].l[0],
               lt(global.v[n], p8[K]) ? "exact" : "?");
    printf("DONE k=%d tasks=%zu\n", K, tasks.size());
}
