// Larger exact one-tick product for the directed schedules.
// Table rows and edge order agree with groupings-expanded/product.inc.
// The original path uses three 10-bit fields. Here states use 20 bits each.
// Avoid any table proportional to the square of the number of reader states.
#include "normalize.inc"
#include "score.inc"

namespace {
using Key = std::uint64_t;

constexpr int bits = 20, mask = (1 << bits) - 1;
Key pack(int q, int u, int r, int t) {
    return Key(q) << (3*bits) | Key(u) << (2*bits) | Key(r) << bits | Key(t);
}

// Populated in BFS order. Reuse storage but never the contents between calls.
struct Work {
    std::vector<Key> keys, cuts;
    std::vector<int> slots, pairs;
    std::vector<unsigned long long> marked;
    int shift;

    void clear(int limit) {
        keys.clear();
        keys.reserve(limit);
        shift = 63;
        while ((Key(1) << (64-shift)) < 2*Key(limit)) --shift;
        slots.assign(Key(1) << (64-shift), 0);
        pairs.clear();
        marked.clear();
        cuts.clear();
    }

    int intern(Key k, int limit) {
        auto i = (k * 11400714819323198485ULL) >> shift;
        while (slots[i] && keys[slots[i]] != k) i = (i+1) & (slots.size()-1);
        if (!slots[i]) {
            if (int(keys.size()) == limit) return -1;
            slots[i] = int(keys.size());
            keys.push_back(k);
        }
        return slots[i];
    }

    // Compact instances use a bit vector. Sort sparse keys on larger readers.
    int add(Key k) {
        if (marked.empty()) {
            cuts.push_back(k);
            return 0;
        }
        auto &v = marked[k >> 6];
        auto bit = 1ULL << (k & 63);
        int fresh = !(v & bit);
        v |= bit;
        return fresh;
    }
};

int build(int code, int n, const int *a, int limit, int *edges, int *size,
          int *cutCount, int *raw) {
    if (code < 0 || code >= 46656 || n < 1 || n > mask+1 ||
        limit < 1 || limit > (1 << 24)) return -2;
    int step[8], emit[8];
    for (int k = 0; k < 6; ++k, code /= 6) {
        step[k] = code % 6 / 2;
        emit[k] = code % 2;
    }
    for (int q = 0; q < 3; ++q)
        if (emit[2*step[2*step[2*q]]]) return -2;
    for (int i = 0; i < 2; ++i) {
        step[6+i] = step[i];
        emit[6+i] = 0;
    }

    static thread_local Work w;
    w.clear(limit);
    w.keys.push_back(pack(3,0,0,0));  // root, never a child
    const Key area = Key(n)*n;
    if (n <= 1024) w.marked.assign((6*area+63)/64, 0);
    int count = 0;
    for (int i = 0; i < int(w.keys.size()); ++i) {
        auto k = w.keys[i];
        int q = k >> (3*bits), u = (k >> (2*bits)) & mask;
        int r = (k >> bits) & mask, t = k & mask;
        if (i) {
            Key base = (Key(q)*n + u)*n;
            count += w.add(base+r);
            count += w.add(base+3*area+t);
        }
        for (int b = 0; b < 2; ++b) {
            int j = 2*q+b, v = q == 3 ? r : a[3*r+emit[j]];
            int h = w.intern(pack(step[j], a[3*u+b], v, emit[j] ? v : t), limit);
            if (h < 0) return -1;
            raw[3*i+b] = h;
        }
        int s = a[3*u+2];
        raw[3*i+2] = -1;
        if (s < 0) continue;
        // Finalize a copy of the output reader with two zero padding bits.
        for (int b = 0; b < 2; ++b) {
            int j = 2*q;
            if (q != 3) r = a[3*r+emit[j]];
            if (emit[j]) t = r;
            q = step[j];
        }
        int d = a[3*t+2];
        if (d < 0 || d >= 1024 || s >= 1024) return -2;
        raw[3*i+2] = 1024*s + d;
        w.pairs.push_back(1024*s + d);
    }
    if (w.marked.empty()) {
        std::sort(w.cuts.begin(), w.cuts.end());
        count = int(std::unique(w.cuts.begin(), w.cuts.end())-w.cuts.begin());
    }
    std::sort(w.pairs.begin(), w.pairs.end());
    auto end = std::unique(w.pairs.begin(), w.pairs.end());
    for (auto it = w.pairs.begin(); it != end; ++it) {
        *edges++ = *it / 1024;
        *edges++ = *it % 1024;
    }
    *size = int(w.keys.size());
    *cutCount = count;
    return int(end-w.pairs.begin());
}
}

extern "C" int forward(int code, int n, const int *table, int limit,
                       int *edges, int *size, int *cuts, int *raw) {
    try { return build(code, n, table, limit, edges, size, cuts, raw); }
    catch (...) { return -2; }
}

// Every parent class determines the true move. Its forward product already
// includes the domain flag. Relabel in BFS order and minimize directly.
extern "C" int split(int n, const int *raw, int s, int d, int groups,
                     const int *moves, int *out, int *childMoves) {
    if (groups < 1 || groups >= 1024 || n <= 0) return -2;
    try {
        std::vector<int> ids(2*groups, -1);
        int count = 0;
        for (int i = 0; i < n; ++i) {
            int pair = raw[3*i+2], label = -1;
            if (pair >= 0) {
                int src = pair / 1024;
                if (src >= groups) return -2;
                int &id = ids[2*src + int(src == s && pair%1024 == d)];
                if (id < 0) {
                    id = count;
                    childMoves[count++] = moves[src];
                }
                label = id;
            }
            out[3*i] = raw[3*i];
            out[3*i+1] = raw[3*i+1];
            out[3*i+2] = label;
        }
        if (count != groups+1) return -2;
        return oel_normalize::minimize(n, out, count);
    } catch (...) { return -2; }
}
