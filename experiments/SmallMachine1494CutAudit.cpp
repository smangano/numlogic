// Independent check of fertile.cpp. A vertex is an index, never a block of bits.
// Input per cut: d p H followed by p integers 2*state+emission at the boundary.
// Output per height: d h live-vertices followed by all A-cycle lengths (with phase).
// With --returns the first input field is the machine (1494 or 11286).
// Report the return statistics below for each phase instead of cycle lengths.
#include <algorithm>
#include <array>
#include <climits>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Row = array<int, 3>;
using Graph = vector<Row>;
constexpr Row empty_row = {-1, -1, -1};

// g[v][q] = 2*w+b means a strip entered in q goes to vertex w and
// emits b at the lower edge. Appending a new bottom bit x to v means
// appending b to w. Only the new cell needs to be evaluated.
Graph extend(const Graph& g, const array<int, 6>& cells) {
    Graph next(2*g.size(), empty_row);
    for (int v = 0; v < int(g.size()); ++v) {
        for (int x : {0, 1}) {
            for (int q : {0, 1, 2}) {
                int cell = cells[2*q+x];
                int target = g[v][cell/2];
                if (target >= 0) next[2*v+x][q] = 2*target + cell%2;
            }
        }
    }
    return next;
}

// First delete vertices without arbitrarily long pasts. In the remaining
// graph, removing a sink cannot destroy the incoming edges of a live vertex.
void trim(Graph& g, vector<int>& ends) {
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
    // Phases occupy contiguous ranges. Each old vertex had two children.
    int size = 0, at = 0;
    for (int& end : ends) {
        for (; at < 2*end; ++at) count[at] = count[at] ? size++ : -1;
        end = size;
    }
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

// One lap is a partial map on the blocks of the chosen starting phase.
// Keep every start. Mark distinct endpoints once to count S intersect I.
void returns(const Graph& g, const vector<int>& ends, int machine, int height) {
    int start = 0;
    for (int phase = 0; phase < int(ends.size()); ++phase) {
        int end = ends[phase], n = end-start;
        vector<int> ret(n, -1);
        vector<bool> image(n);
        int s = 0, u = 0, overlap = 0, twice = 0, fixed = 0;
        for (int x = start; x < end; ++x) {
            int y = x;
            for (size_t j = 0; j < ends.size(); ++j) {
                int a = g[y][0];
                if (a < 0) { y = -1; break; }
                y = a/2;
            }
            if (y < 0) continue;
            if (y < start || y >= end) throw logic_error("lap changed phase");
            ret[x-start] = y-start;
            image[y-start] = true;
            ++s;
            fixed += x == y;
        }
        for (int x = 0; x < n; ++x) {
            u += image[x];
            overlap += image[x] && ret[x] >= 0;
            twice += ret[x] >= 0 && ret[ret[x]] >= 0;
        }
        cout << machine << ' ' << height << ' ' << phase << ' ' << n << ' '
             << s << ' ' << u << ' ' << overlap << ' ' << twice << ' ' << fixed << '\n';
        start = end;
    }
}

int main(int argc, char** argv) {
    bool stats = argc == 2 && string(argv[1]) == "--returns";
    if (argc != 1 && !stats) return 2;
    int d, p, limit;
    while (cin >> d >> p >> limit) {
        if (p < 1 || p > INT_MAX/6 || limit < 1) return 2;
        int machine = stats ? d : 1494;
        if (machine != 1494 && machine != 11286) return 2;
        // Low base-six digit first, each digit is 2*next_state + emission.
        array<int, 6> cells;
        int digits = machine;
        for (int& cell : cells) {
            cell = digits%6;
            digits /= 6;
        }
        Graph g(p, empty_row);
        vector<int> ends(p);
        iota(ends.begin(), ends.end(), 1);
        for (int t = 0; t < p; ++t) {
            int code;
            if (!(cin >> code) || code < 0 || code > 5) return 2;
            g[t][code/2] = 2*((t+1)%p) + code%2;
        }
        for (int h = 1; h <= limit && !g.empty(); ++h) {
            if (g.size() > INT_MAX/6) return 2;
            g = extend(g, cells);
            trim(g, ends);
            if (stats) {
                returns(g, ends, machine, h);
                continue;
            }
            cout << d << ' ' << h << ' ' << g.size();
            for (int period : periods(g)) cout << ' ' << period;
            cout << '\n';
        }
    }
    return cin.eof() ? 0 : 2;
}
