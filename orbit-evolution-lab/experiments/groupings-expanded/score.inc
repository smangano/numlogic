#ifndef OEL_EXPANDED_SCORE_INC
#define OEL_EXPANDED_SCORE_INC

#include <algorithm>
#include <bitset>
#include <cstdint>
#include <limits>
#include <numeric>
#include <utility>
#include <vector>

// Native equivalents of grouping_graph.score and grouping_search.signature.
// Only the pilot's bounded total graphs with lexicographically sorted edges
// enter here. The Python routines remain the reference for differential tests.
namespace expanded_score {
using Row = std::vector<std::int64_t>;
using Graph = std::vector<std::vector<int>>;

// A word of length d is indexed by its d low bits. Work backwards from
// the empty suffix and prepend the move of the vertex being left.
int signature(const Graph &out, const int *moves, unsigned long long &missing) {
    using Words = std::bitset<256>;
    std::vector<Words> prev(out.size(), Words(1)), next(out.size());
    missing = 0xfffffffffffffffcULL;
    int count = 0;
    for (int d = 1; d <= 8; ++d) {
        Words all;
        for (int i = 0; i < int(out.size()); ++i) {
            Words w;
            if (moves[i] == 1 || moves[i] == -2) {
                for (int j : out[i]) w |= prev[j];
                if (moves[i] == -2) w <<= 1 << (d - 1);
            }
            next[i] = w;
            all |= w;
        }
        count += int(all.count());
        if (d <= 5) missing ^= all.to_ullong() << (1 << d);
        prev.swap(next);
    }
    return count;
}

// Peel vertices with no incoming edges. In particular, an unsuccessful
// early rate estimate has an acyclic tight graph and needs no root searches.
std::vector<int> cycle(const Graph &tight) {
    const int n = int(tight.size());
    std::vector<int> degree(n), q(n), seen(n, -1), parent(n), depth(n);
    for (const auto &row : tight)
        for (int j : row) ++degree[j];
    int end = 0;
    for (int i = 0; i < n; ++i)
        if (!degree[i]) q[end++] = i;
    for (int k = 0; k < end; ++k)
        for (int j : tight[q[k]])
            if (!--degree[j]) q[end++] = j;

    // Sorted BFS restricted to vertices above root picks the least rotation.
    // Later roots can only improve the length, never a tie.
    std::vector<int> best;
    for (int root = 0; root < n; ++root) {
        if (!degree[root]) continue;
        q[0] = root;
        end = 1;
        parent[root] = -1;
        depth[root] = 1;
        for (int k = 0; k < end; ++k) {
            const int i = q[k];
            if (!best.empty() && depth[i] >= int(best.size())) break;
            if (std::binary_search(tight[i].begin(), tight[i].end(), root)) {
                best.clear();
                for (int v = i; v != -1; v = parent[v]) best.push_back(v);
                std::reverse(best.begin(), best.end());
                if (best.size() == 1) return best;
                break;
            }
            for (int j : tight[i]) {
                if (j <= root || seen[j] == root) continue;
                seen[j] = root;
                parent[j] = i;
                depth[j] = depth[i] + 1;
                q[end++] = j;
            }
        }
    }
    return best;
}

int compute(const Graph &out, const int *moves, int *result, unsigned long long &missing) {
    const int n = int(out.size());
    // With n <= 1024 and int moves, even products of a walk difference
    // and a denominator fit in int64_t. Reject an unrepresentable ABI result.
    std::vector<Row> walks(1, Row(n));
    for (int t = std::min(4, n); ; t = std::min(t * 2, n)) {
        while (int(walks.size()) <= t) {
            const Row &prev = walks.back();
            Row next(n);
            for (int i = 0; i < n; ++i) {
                auto best = prev[out[i].front()];
                for (int j : out[i]) best = std::max(best, prev[j]);
                next[i] = moves[i] + best;
            }
            walks.push_back(std::move(next));
        }

        // Karp's max-min slope at horizon t. At any t, the minimum for
        // each start ensures W_t - t*r <= max_{k<t}(W_k - k*r).
        // Thus this maximum is a feasible potential and r an upper bound.
        // A tight cycle certifies equality. At t=n Karp guarantees one.
        std::int64_t a = std::numeric_limits<int>::min(), b = 1;
        for (int i = 0; i < n; ++i) {
            std::int64_t u = walks[t][i], v = t;
            for (int k = 1; k < t && u * b > a * v; ++k) {
                const auto diff = walks[t][i] - walks[k][i];
                if (diff * v < u * (t - k)) {
                    u = diff;
                    v = t - k;
                }
            }
            if (u * b > a * v) {
                a = u;
                b = v;
            }
        }
        const auto divisor = std::gcd(a, b);
        a /= divisor;
        b /= divisor;

        // Feasibility bounds all adjusted paths. Every price is attained
        // by one of the stored paths, so the allowance is sharp as well.
        Row price(n);
        for (int k = 1; k < t; ++k)
            for (int i = 0; i < n; ++i)
                price[i] = std::max(price[i], b * walks[k][i] - a * k);
        Graph tight(n);
        for (int i = 0; i < n; ++i)
            for (int j : out[i])
                if (price[i] == b * moves[i] - a + price[j]) tight[i].push_back(j);
        const auto best = cycle(tight);
        if (best.empty()) {
            if (t == n) return -2;
            continue;
        }

        const auto bounds = std::minmax_element(price.begin(), price.end());
        const auto span = *bounds.second - *bounds.first;
        if (a < std::numeric_limits<int>::min() || a > std::numeric_limits<int>::max()
            || span > std::numeric_limits<int>::max()) return -3;
        result[0] = int(a);
        result[1] = int(b);
        result[2] = int(span);
        result[3] = signature(out, moves, missing);
        std::copy(best.begin(), best.end(), result + 4);
        return int(best.size());
    }
}
}  // namespace expanded_score

// Interleaved sorted edges, result[n+4] = [a,b,b*K,A,...cycle].
// Return cycle length, or a negative status on invalid input or failure.
extern "C" int score(int n, const int *moves, int ne, const int *edges,
                     int *result, unsigned long long *missing) {
    if (n <= 0 || n > 1024 || ne < n || !moves || !edges || !result || !missing) return -1;
    try {
        expanded_score::Graph out(n);
        int last = -1;
        for (int k = 0; k < ne; ++k, edges += 2) {
            const int i = edges[0], j = edges[1];
            if (i < 0 || i >= n || i < last || j < 0 || j >= n) return -1;
            if (!out[i].empty() && j < out[i].back()) return -1;
            out[i].push_back(j);
            last = i;
        }
        for (const auto &row : out)
            if (row.empty()) return -1;
        return expanded_score::compute(out, moves, result, *missing);
    } catch (...) {
        return -4;
    }
}

#endif
