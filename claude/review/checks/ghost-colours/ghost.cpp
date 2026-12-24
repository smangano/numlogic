// Scanner with a ghost colour on each cell.  Reads seed patterns (low cell first, '.'=0) from stdin.
// usage: ghost START K RULE WEIGHTS INIT [maxticks]
//   RULE: 6K digits, index (q*2+b)*K+col, q=A,B,C -> new colour written with the output bit
//   WEIGHTS: 2K digits, index b*K+col  (cost of a cell below the top)
//   INIT: 2 digits: colour of seed zeros, colour of seed ones.  Padding zeros above the top have colour INIT[0].
// Reports the largest total rise of the potential along the orbit, and the longest wait for the potential to come back down.
#include <bits/stdc++.h>
using namespace std;
int K; int rule[3][2][8]; int wt[2][8]; int init0, init1;
const int nq[3][2] = {{1,2},{2,1},{2,0}};   // A:0->B,1->C ; B:0->C,1->B ; C:0->C,1->A
const int ob[3][2] = {{1,0},{1,1},{0,1}};
struct Cell { unsigned char b, c; };
typedef vector<Cell> Tape;
Tape stepT(const Tape& x, int start) {
    Tape y; y.reserve(x.size() + 2);
    int q = start; size_t i = 0;
    while (i < x.size() || q != 2) {
        int b = i < x.size() ? x[i].b : 0, c = i < x.size() ? x[i].c : init0;
        Cell o; o.b = ob[q][b]; o.c = rule[q][b][c]; q = nq[q][b];
        if (i > 0) y.push_back(o);
        i++;
    }
    while (!y.empty() && y.back().b == 0) y.pop_back();
    return y;
}
long pot(const Tape& x) { long s = 0; for (auto& c : x) s += wt[c.b][c.c]; return s; }
int main(int argc, char** argv) {
    int start = argv[1][0] - 'A'; K = atoi(argv[2]);
    string R = argv[3], W = argv[4], I = argv[5];
    int maxt = argc > 6 ? atoi(argv[6]) : 0;
    for (int q = 0; q < 3; q++) for (int b = 0; b < 2; b++) for (int c = 0; c < K; c++) rule[q][b][c] = R[(q*2+b)*K+c] - '0';
    for (int b = 0; b < 2; b++) for (int c = 0; c < K; c++) wt[b][c] = W[b*K+c] - '0';
    init0 = I[0] - '0'; init1 = I[1] - '0';
    string line; long worstRise = -1, worstWait = -1, worstEx = -99, worstAny = -1; string sRise, sWait, sEx, sAny; long cnt = 0;
    while (getline(cin, line)) {
        Tape x; for (char ch : line) { Cell c; c.b = ch == '1'; c.c = c.b ? init1 : (ch == ':' ? 1 : init0); x.push_back(c); }
        while (!x.empty() && x.back().b == 0) x.pop_back();
        int n = x.size(); int T = maxt ? maxt : 6 * n + 400;
        vector<long> p; vector<int> w;
        for (int t = 0; t < T; t++) { p.push_back(pot(x)); w.push_back(x.size()); x = stepT(x, start); }
        long rise = 0; for (int t = 0; t < T; t++) rise = max(rise, p[t] - p[0]);
        long mn = p[0], anyr = 0; for (int t = 0; t < T; t++) { mn = min(mn, p[t]); anyr = max(anyr, p[t] - mn); }
        if (anyr > worstAny) { worstAny = anyr; sAny = line; }
        long ex = -99; for (int t = 0; t < T; t++) ex = max(ex, (long)w[t] - p[0]);
        // longest wait: for t in first half, least s>=1 with p[t+s] <= p[t]
        long wait = 0;
        for (int t = 0; t < T / 2; t++) { int s = 1; while (t + s < T && p[t+s] > p[t]) s++; if (t + s >= T) s = 9999; wait = max(wait, (long)s); }
        if (rise > worstRise) { worstRise = rise; sRise = line; }
        if (wait > worstWait) { worstWait = wait; sWait = line; }
        if (ex > worstEx) { worstEx = ex; sEx = line; }
        cnt++;
    }
    printf("%ld seeds; largest rise from the seed %ld at %s; largest rise from any later point %ld at %s; largest (width - start potential) %ld at %s\n", cnt, worstRise, sRise.c_str(), worstAny, sAny.c_str(), worstEx, sEx.c_str());
}
