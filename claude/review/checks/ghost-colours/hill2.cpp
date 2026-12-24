// Adversarial search for the rounded-count return law (L): hill-climb on seeds to maximise the longest wait
// until the count, rounded up to r mod 4, is again no larger.
// usage: hill2 START K RULE WEIGHTS r n restarts iters seed [file-of-start-seeds]
#include <bits/stdc++.h>
using namespace std;
int K; int rule[3][2][8]; int wt[2][8];
const int nq[3][2] = {{1,2},{2,1},{2,0}};
const int ob[3][2] = {{1,0},{1,1},{0,1}};
struct Cell { unsigned char b, c; };
typedef vector<Cell> Tape;
int start_, r_;
Tape stepT(const Tape& x) {
    Tape y; y.reserve(x.size() + 2);
    int q = start_; size_t i = 0;
    while (i < x.size() || q != 2) {
        int b = i < x.size() ? x[i].b : 0, c = i < x.size() ? x[i].c : 0;
        Cell o; o.b = ob[q][b]; o.c = rule[q][b][c]; q = nq[q][b];
        if (i > 0) y.push_back(o);
        i++;
    }
    while (!y.empty() && y.back().b == 0) y.pop_back();
    return y;
}
long pot(const Tape& x) { long s = 0; for (auto& c : x) s += wt[c.b][c.c]; return s; }
const int W = 80;
long score(const string& s) {
    Tape x; for (char ch : s) { Cell c; c.b = ch == '1'; c.c = 0; x.push_back(c); }
    while (!x.empty() && x.back().b == 0) x.pop_back();
    int n = x.size(); int T = 4 * n + 150 + W;
    vector<long> q(T);
    for (int t = 0; t < T; t++) { long p = pot(x); q[t] = p + (((r_ - p) % 4) + 4) % 4; x = stepT(x); }
    long best = 0;
    for (int t = 0; t + W < T; t++) { int w = W; for (int s2 = 1; s2 <= W; s2++) if (q[t + s2] <= q[t]) { w = s2; break; } if (w > best) best = w; }
    return best;
}
int main(int argc, char** argv) {
    start_ = argv[1][0] - 'A'; K = atoi(argv[2]); string R = argv[3], Wt = argv[4]; r_ = atoi(argv[5]);
    int n = atoi(argv[6]), restarts = atoi(argv[7]), iters = atoi(argv[8]); mt19937 rng(atoi(argv[9]));
    for (int q = 0; q < 3; q++) for (int b = 0; b < 2; b++) for (int c = 0; c < K; c++) rule[q][b][c] = R[(q*2+b)*K+c] - '0';
    for (int b = 0; b < 2; b++) for (int c = 0; c < K; c++) wt[b][c] = Wt[b*K+c] - '0';
    if (argc > 10) { // just score the seeds in a file
        ifstream f(argv[10]); string s; long mx = 0; string ms; long cnt = 0;
        while (f >> s) { long sc = score(s); cnt++; if (sc > mx) { mx = sc; ms = s; } }
        printf("start %c rule %s r=%d: %ld seeds, longest wait %ld at %s\n", "ABC"[start_], R.c_str(), r_, cnt, mx, ms.c_str()); return 0;
    }
    long gbest = -1; string gs;
    for (int r = 0; r < restarts; r++) {
        double p = (double[]){0.08, 0.2, 0.5, 0.8}[rng() % 4];
        string s(n, '.'); for (int i = 0; i < n; i++) if ((rng() % 1000) < p * 1000) s[i] = '1'; s[n-1] = '1';
        long cur = score(s);
        for (int it = 0; it < iters; it++) {
            string t = s; int kind = rng() % 4;
            if (kind == 0) { int i = rng() % (n - 1); t[i] = t[i] == '1' ? '.' : '1'; }
            else if (kind == 1) { int i = rng() % (n - 1), j = rng() % (n - 1); swap(t[i], t[j]); }
            else if (kind == 2) { int i = rng() % (n - 2); int len = 1 + rng() % 6; for (int j = i; j < min(n - 1, i + len); j++) t[j] = (rng() & 1) ? '1' : '.'; }
            else { int i = rng() % (n - 1); t.erase(t.begin() + i); t.insert(t.begin() + rng() % (n - 1), (rng() & 1) ? '1' : '.'); t[n-1] = '1'; }
            long sc = score(t);
            if (sc >= cur) { cur = sc; s = t; }
        }
        if (cur > gbest) { gbest = cur; gs = s; }
        printf("  restart %d: %ld\n", r, cur); fflush(stdout);
    }
    printf("start %c rule %s weights %s r=%d n=%d: longest wait %ld at %s\n", "ABC"[start_], R.c_str(), Wt.c_str(), r_, n, gbest, gs.c_str());
}
