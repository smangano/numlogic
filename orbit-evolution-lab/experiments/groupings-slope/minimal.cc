// Standalone Moore minimality check. Each row contains the two successor
// indices in bit order, followed by the output (-1 is a distinct output).
#include <algorithm>
#include <climits>
#include <numeric>
#include <vector>

namespace {
using std::vector;
static_assert(sizeof(int) == 4);

int check(int n, const int *t) {
    if (!t || n <= 0 || n > INT_MAX / 3) return -1;
    for (int i = 0; i < n; ++i) {
        for (int b = 0; b < 2; ++b)
            if (t[3*i+b] < 0 || t[3*i+b] >= n) return -1;
        if (t[3*i+2] < -1) return -1;
    }

    // The discovered BFS queue must always be exactly [0, discovered).
    int discovered = 1;
    for (int i = 0; i < n; ++i) {
        if (i >= discovered) return 0;
        for (int b = 0; b < 2; ++b) {
            int j = t[3*i+b];
            if (j > discovered) return 0;
            if (j == discovered) ++discovered;
        }
    }

    // States of one class occupy a contiguous interval. Its first offset is
    // the class ID. Only the lengths at interval starts are meaningful.
    vector<int> state(n), pos(n), color(n), length(n);
    std::iota(state.begin(), state.end(), 0);
    auto label = [&](int i) { return t[3*i+2]; };
    std::sort(state.begin(), state.end(), [&](int i, int j) { return label(i) < label(j); });
    int classes = 0;
    for (int i = 0, start = 0; i < n; ++i) {
        if (!i || label(state[i]) != label(state[i-1])) {
            start = i;
            ++classes;
        }
        pos[state[i]] = i;
        color[state[i]] = start;
        ++length[start];
    }
    if (classes == n) return 1;
    if (classes == 1) return 0;

    // Predecessors of v are pred[offset[v] .. offset[v+1]).
    vector<int> offset(n+1), pred(2*n);
    for (int i = 0; i < n; ++i)
        for (int b = 0; b < 2; ++b) ++offset[t[3*i+b]];
    std::partial_sum(offset.begin(), offset.end(), offset.begin());
    for (int i = 0; i < n; ++i)
        for (int b = 0; b < 2; ++b) pred[--offset[t[3*i+b]]] = i;

    // Synchronous Moore rounds. Only changed successor signatures need
    // reconsideration after the first round. Stable bucket passes visit
    // only used buckets, even in rounds with very few affected states.
    vector<int> dirty = state, used, head(n, -1), link(n);
    vector<char> boundary(n), queued(n);
    used.reserve(n);
    auto group = [&](auto key) {
        used.clear();
        for (auto it = dirty.rbegin(); it != dirty.rend(); ++it) {
            int v = *it, k = key(v);
            if (head[k] == -1) used.push_back(k);
            link[v] = head[k];
            head[k] = v;
        }
        int i = 0;
        for (int k : used) {
            for (int v = head[k]; v != -1; v = link[v]) dirty[i++] = v;
            head[k] = -1;
        }
    };
    auto zero = [&](int v) { return color[t[3*v]]; };
    auto one = [&](int v) { return color[t[3*v+1]]; };
    while (!dirty.empty()) {
        group(one);
        group(zero);
        group([&](int v) { return color[v]; });
        const int count = static_cast<int>(dirty.size());
        // Freeze all signature comparisons before any color changes.
        for (int i = 1; i < count; ++i) {
            int a = dirty[i-1], b = dirty[i];
            boundary[i] = zero(a) != zero(b) || one(a) != one(b);
        }
        used.clear();  // reuse storage for the next round
        for (int first = 0, last; first < count; first = last) {
            int start = color[dirty[first]], end = start + length[start];
            last = first + 1;
            while (last < count && color[dirty[last]] == start) ++last;

            // Untouched members share the previous signature. No changed
            // signature can match it, since class IDs are never recycled.
            int tail = end - (last - first);
            for (int i = first; i < last; ++i) {
                int a = pos[dirty[i]], b = tail + (i - first);
                std::swap(state[a], state[b]);
                pos[state[a]] = a;
                pos[state[b]] = b;
            }
            int largest = start;
            length[start] = tail - start;
            for (int i = first, j; i < last; i = j) {
                j = i + 1;
                while (j < last && !boundary[j]) ++j;
                int slot = tail + (i - first);
                length[slot] = j - i;
                if (length[slot] > length[largest]) largest = slot;
            }
            // Keep the largest child's ID. A rotation is needed only if
            // the untouched prefix is no longer than the changed suffix.
            if (largest != start) {
                int stop = largest + length[largest];
                std::rotate(state.begin()+start, state.begin()+largest, state.begin()+stop);
                std::rotate(length.begin()+start, length.begin()+largest, length.begin()+stop);
                for (int k = start; k < stop; ++k) pos[state[k]] = k;
            }
            for (int s = start + length[start]; s < end; s += length[s]) {
                ++classes;
                for (int k = s; k < s + length[s]; ++k) {
                    int v = state[k];
                    color[v] = s;
                    for (int p = offset[v]; p < offset[v+1]; ++p) {
                        int u = pred[p];
                        if (!queued[u]) {
                            queued[u] = true;
                            used.push_back(u);
                        }
                    }
                }
            }
        }
        if (classes == n) return 1;
        dirty.swap(used);
        for (int u : dirty) queued[u] = false;
    }
    // Each ID change at least halves the class size. With two outgoing
    // edges per state the total work is O(n log n), space O(n).
    return 0;
}
}  // namespace

// 1: reachable in BFS order and minimal. 0: fails one of these checks.
// -1: malformed argument or table. -2: allocation or other C++ failure.
extern "C" int minimal(int n, const int *table) {
    try {
        return check(n, table);
    } catch (...) {
        return -2;
    }
}
