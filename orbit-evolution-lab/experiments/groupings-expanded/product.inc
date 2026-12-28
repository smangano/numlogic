#ifndef OEL_EXPANDED_PRODUCT_INC
#define OEL_EXPANDED_PRODUCT_INC

#include <algorithm>
#include <cstdint>
#include <vector>

namespace oel_forward {

using Word = std::uint32_t;

// q=3 marks the root. All three reader states fit in ten bits.
inline Word pack(int q, int u, int r, int t) {
    return (Word(q) << 30) | (Word(u) << 20) | (Word(r) << 10) | Word(t);
}

struct Workspace {
    std::vector<Word> queue, slots;
    std::vector<int> pairs;
    std::vector<std::uint64_t> bits;

    bool mark(int index) {
        auto &word = bits[index >> 6];
        auto mask = std::uint64_t(1) << (index & 63);
        bool fresh = !(word & mask);
        word |= mask;
        return fresh;
    }
};

inline int build(int code, int n, const int *joint, int limit, int *edges,
                 int *forward, int *cuts, int source, int dest, int *raw) {
    if (code < 0 || code >= 46656 || n < 1 || n > 1024 || source < -2 ||
        !joint || !edges || !forward || !cuts || (source != -2 && !raw))
        return -2;
    if (limit <= 0) return -1;
    if (limit > (1 << 30)) return -2;
    for (int i = 0; i < 3*n; ++i)
        if (joint[i] < -(i%3 == 2) || joint[i] >= n) return -2;
    int next[8], emit[8];
    for (int i = 0; i < 6; ++i, code /= 6) {
        next[i] = code % 6 / 2;
        emit[i] = code % 2;
    }
    // The first wire is dropped, even for the empty input's first padding bit.
    next[6] = next[0];
    next[7] = next[1];
    int last[4];
    for (int q = 0; q <= 3; ++q) {
        int second = 2*next[2*q];
        if (q != 3 && emit[2*next[second]]) return -2;  // nonsilent tail
        last[q] = (q == 3 ? 0 : emit[2*q]) + 2*emit[second];
    }

    // Open addressing, with indices into the BFS queue. State zero is never
    // a child, so it doubles as the empty-slot marker. No witnesses needed.
    static thread_local Workspace work;
    const Word capacity = Word(std::min<long long>(limit, 1 + 3LL*n*n*n));
    int shift = 31;
    while ((Word(1) << (32-shift)) < 2*capacity) --shift;
    const Word mask = (Word(1) << (32-shift)) - 1;
    work.slots.assign(mask+1, 0);
    auto &queue = work.queue;
    queue.clear();
    queue.reserve(capacity);
    queue.push_back(pack(3, 0, 0, 0));
    for (Word i = 0; i < queue.size(); ++i) {
        Word key = queue[i];
        int q = key >> 30, u = (key >> 20) & 1023;
        int r = (key >> 10) & 1023, t = key & 1023;
        for (int b = 0; b < 2; ++b) {
            int row = 2*q + b;
            int a = q == 3 ? 0 : emit[row];
            int v = q == 3 ? r : joint[3*r + a];
            Word child = pack(next[row], joint[3*u + b], v, a ? v : t);
            Word slot = (child * 2654435769u) >> shift;
            while (work.slots[slot] && queue[work.slots[slot]] != child)
                slot = (slot+1) & mask;
            Word &id = work.slots[slot];
            if (!id) {
                if (queue.size() >= Word(limit)) return -1;
                id = Word(queue.size());
                queue.push_back(child);
            }
            if (source != -2) raw[3*i + b] = int(id);
        }
    }

    // For each nonempty prefix, the all-false guesses of coverage._closure
    // read the entire output r. A true guess freezes the reader at t: switch
    // just after the last emitted one, or start true if there was none.
    // Conversely these are the only two possible final guesses and outputs.
    // All input and output charges are one, so credits never increase. Only
    // the distinct keys are needed here, not the maximum credit per key.
    const int area = n*n;
    work.bits.assign((7*area + 63)/64, 0);
    auto &pairs = work.pairs;
    pairs.clear();
    int count = 0;
    for (Word i = 0; i < queue.size(); ++i) {
        Word key = queue[i];
        int q = key >> 30, u = (key >> 20) & 1023;
        int r = (key >> 10) & 1023, t = key & 1023;
        if (i != 0) {
            int base = (q*n + u)*n;
            count += work.mark(base + r);
            count += work.mark(3*area + base + t);
        }
        int s = joint[3*u + 2], label = -1;
        if (s >= 0) {
            // Finish a copy with two zeroes, retaining the last one only.
            switch (last[q]) {
                case 0: break;
                case 1: t = joint[3*r + 1]; break;
                case 2: t = joint[3*(q == 3 ? r : joint[3*r]) + 1]; break;
                case 3: t = joint[3*joint[3*r + 1] + 1]; break;
            }
            int d = joint[3*t + 2];
            if (d < 0) return -2;
            int pair = s*n + d;
            if (work.mark(6*area + pair)) pairs.push_back(pair);
            label = source == -1 ? d : 2*s + (s == source && d == dest);
        }
        if (source != -2) raw[3*i + 2] = label;
    }
    std::sort(pairs.begin(), pairs.end());
    for (int pair : pairs) {
        *edges++ = pair / n;
        *edges++ = pair % n;
    }
    *forward = int(queue.size());
    *cuts = count;
    return int(pairs.size());
}

} // namespace oel_forward

// Tables are interleaved (zero step, one step, label), with root 0 and -1
// for invalid outputs. Reserve 2*limit edge ints and 3*limit raw ints.
// source=-2 skips raw, -1 selects uniform, otherwise split (source,dest).
// Returns edge count, -1 on forward overflow, -2 on invalid data or failure.
extern "C" int product(int code, int n, const int *joint, int limit, int *edges,
                       int *forward, int *cuts, int source, int dest, int *raw) {
    try {
        return oel_forward::build(code, n, joint, limit, edges, forward, cuts,
                                  source, dest, raw);
    } catch (...) {
        return -2;
    }
}

#endif
