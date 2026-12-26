// Independent check of fertile.cpp. A vertex is an index, never a block of bits.
// Input per cut: d p H followed by p integers 2*state+emission at the boundary.
// Output per height: d h live-vertices followed by all A-cycle lengths (with phase).
#include <algorithm>
#include <array>
#include <climits>
#include <iostream>
#include <vector>
using namespace std;

using Row = array<int, 3>;
using Graph = vector<Row>;
constexpr Row empty_row = {-1, -1, -1};

// g[v][q] = 2*w+b means a strip entered in q goes to vertex w and
// emits b at the lower edge. Appending a new bottom bit x to v means
// appending b to w. Only the new cell needs to be evaluated.
Graph extend(const Graph& g) {
    Graph next(2*g.size(), empty_row);
    for (int v = 0; v < int(g.size()); ++v) {
        for (int x : {0, 1}) {
            for (int q : {0, 1, 2}) {
                int e = x ^ (q != 0);
                int above = e ? (q+1) % 3 : 0;
                int target = g[v][above];
                if (target >= 0) next[2*v+x][q] = 2*target + e;
            }
        }
    }
    return next;
}

// First delete vertices without arbitrarily long pasts. In the remaining
// graph, removing a sink cannot destroy the incoming edges of a live vertex.
void trim(Graph& g) {
    int n = int(g.size());
    vector<int> count(n), stack;
    for (auto row : g) for (int e : row) if (e >= 0) ++count[e/2];
    for (int v = 0; v < n; ++v) if (!count[v]) stack.push_back(v);
    while (!stack.empty()) {
        int v = stack.back();
        stack.pop_back();
        for (int e : g[v]) if (e >= 0 && !--count[e/2]) stack.push_back(e/2);
        g[v] = empty_row;
    }
    vector<int> head(n, -1);
    vector<Row> link(n);
    for (int v = 0; v < n; ++v) {
        count[v] = 0;
        for (int q : {0, 1, 2}) {
            int e = g[v][q];
            if (e < 0) continue;
            ++count[v];
            link[v][q] = head[e/2];
            head[e/2] = 3*v + q;
        }
        if (!count[v]) stack.push_back(v);
    }
    while (!stack.empty()) {
        int v = stack.back();
        stack.pop_back();
        for (int i = head[v]; i >= 0; i = link[i/3][i%3])
            if (!--count[i/3]) stack.push_back(i/3);
    }
    int size = 0;
    for (int& c : count) c = c ? size++ : -1;
    for (int v = 0; v < n; ++v) if (count[v] >= 0) {
        Row row = g[v];
        for (int& e : row) if (e >= 0) {
            int dest = count[e/2];
            e = dest < 0 ? -1 : 2*dest + e%2;
        }
        g[count[v]] = row;
    }
    g.resize(size);
}

// After removing indegree-zero vertices in the A-only graph, precisely
// the vertices on directed cycles remain, one incoming edge each.
vector<int> periods(const Graph& g) {
    int n = int(g.size());
    vector<int> indegree(n), stack, result;
    for (auto row : g) if (row[0] >= 0) ++indegree[row[0]/2];
    for (int v = 0; v < n; ++v) if (!indegree[v]) stack.push_back(v);
    while (!stack.empty()) {
        int e = g[stack.back()][0];
        stack.pop_back();
        if (e >= 0 && !--indegree[e/2]) stack.push_back(e/2);
    }
    for (int v = 0; v < n; ++v) if (indegree[v]) {
        int w = v, length = 0;
        do {
            indegree[w] = 0;
            w = g[w][0]/2;
            ++length;
        } while (w != v);
        result.push_back(length);
    }
    sort(result.begin(), result.end());
    return result;
}

int main() {
    int d, p, limit;
    while (cin >> d >> p >> limit) {
        if (p < 1 || p > INT_MAX/6 || limit < 1) return 2;
        Graph g(p, empty_row);
        for (int t = 0; t < p; ++t) {
            int code;
            if (!(cin >> code) || code < 0 || code > 5) return 2;
            g[t][code/2] = 2*((t+1)%p) + code%2;
        }
        for (int h = 1; h <= limit && !g.empty(); ++h) {
            if (g.size() > INT_MAX/6) return 2;
            g = extend(g);
            trim(g);
            cout << d << ' ' << h << ' ' << g.size();
            for (int period : periods(g)) cout << ' ' << period;
            cout << '\n';
        }
    }
    return cin.eof() ? 0 : 2;
}
