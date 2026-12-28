#ifndef OEL_EXPANDED_NORMALIZE_INC
#define OEL_EXPANDED_NORMALIZE_INC

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <new>
#include <unordered_map>
#include <utility>
#include <vector>

// All tables have root zero and rows (zero target, one target, label).
// Only a Joint interprets -1 as invalid. In particular the raw label -1
// may participate in a perfectly valid output after a redirect.
namespace oel_normalize {

struct State {
    int left, right, valid;
};

// With a small observation, direct indexing is cheap. Keep large Cartesian
// products sparse so even a join near the limit uses O(limit) memory.
template<bool normalize>
int reachable(int n, const int *left, int m, const int *right, int width,
              int limit, int *out, int *moves, int &vertices) {
    constexpr int flags = normalize ? 2 : 1;
    const auto space = std::uint64_t(n) * m * flags;
    std::vector<int> dense;
    std::unordered_map<std::uint64_t, int> sparse, labels;
    if (space <= 4ULL * limit)
        dense.assign(space, -1);
    std::vector<State> queue;
    queue.reserve(std::min<std::uint64_t>(space, limit));
    auto visit = [&](int a, int b, int valid) -> int {
        const auto key = (std::uint64_t(a) * m + b) * flags + valid;
        const int next = int(queue.size());
        if (!dense.empty()) {
            if (dense[key] >= 0) return dense[key];
            if (next >= limit) return -1;
            dense[key] = next;
        } else {
            const auto found = sparse.find(key);
            if (found != sparse.end()) return found->second;
            if (next >= limit) return -1;
            sparse.emplace(key, next);
        }
        queue.push_back({a, b, valid});
        return next;
    };
    visit(0, 0, normalize);
    for (int s = 0; s < int(queue.size()); ++s) {
        const auto [a, b, valid] = queue[s];
        const int i = left[3*a+2], j = right[3*b+2];
        int label = -1;
        if constexpr (normalize) {
            if (valid) {
                const auto key = (std::uint64_t(std::uint32_t(i)) << 32) | std::uint32_t(j);
                const auto [it, added] = labels.emplace(key, vertices);
                if (added) moves[vertices++] = i;
                label = it->second;
            }
        } else {
            if ((i == -1) != (j == -1)) return -2;
            if (i != -1) {
                const auto paired = std::int64_t(i)*width + j;
                if (i < 0 || j < 0 || j >= width || paired > std::numeric_limits<int>::max())
                    return -2;
                label = int(paired);
            }
        }
        out[3*s+2] = label;
        for (int bit = 0; bit < 2; ++bit) {
            const int x = left[3*a+bit], y = right[3*b+bit];
            if (x < 0 || x >= n || y < 0 || y >= m) return -2;
            int t = visit(x, y, normalize ? bit : 0);
            if (t < 0) return t;
            out[3*s+bit] = t;
        }
    }
    return int(queue.size());
}

// Hopcroft refinement. Each block occupies a contiguous slice of 'order'.
// The smaller half of a split gets a new ID, hence a new pair of pending
// splitters. Pending work for the old ID automatically follows the other half.
int minimize(int n, int *table, int vertices) {
    struct Block { int first = 0, end = 0, marked = 0; };
    std::vector<Block> blocks(n);
    std::vector<int> cls(n), order(n), pos(n);
    std::vector<std::array<int, 2>> head(n, {-1, -1}), next(n);
    int count = vertices + 1;  // invalid plus the first-witness vertex IDs
    for (int s = 0; s < n; ++s) {
        cls[s] = table[3*s+2] + 1;
        ++blocks[cls[s]].end;
        for (int b = 0; b < 2; ++b) {
            int t = table[3*s+b];
            next[s][b] = head[t][b];
            head[t][b] = s;
        }
    }
    for (int c = 1; c < count; ++c) {
        blocks[c].first = blocks[c-1].end;
        blocks[c].end += blocks[c].first;
    }
    for (int s = n-1; s >= 0; --s) {
        auto &block = blocks[cls[s]];
        pos[s] = block.first + block.marked++;
        order[pos[s]] = s;
    }
    for (int c = 0; c < count; ++c) blocks[c].marked = 0;

    std::vector<int> sources, touched;
    for (int job = 0; job < 2*count && count < n; ++job) {
        const int bit = job % 2;
        const auto splitter = blocks[job/2];
        sources.clear();
        touched.clear();
        // Collect sources first. Reordering a touched block could otherwise
        // mutate the splitter mid-scan.
        for (int k = splitter.first; k < splitter.end; ++k)
            for (int s = head[order[k]][bit]; s >= 0; s = next[s][bit])
                sources.push_back(s);
        for (int s : sources) {
            auto &block = blocks[cls[s]];
            if (!block.marked) touched.push_back(cls[s]);
            int k = block.first + block.marked++;
            int old = pos[s];
            pos[order[k]] = old;
            pos[s] = k;
            std::swap(order[old], order[k]);
        }
        for (int c : touched) {
            auto &block = blocks[c];
            int mid = block.first + block.marked;
            block.marked = 0;
            if (mid == block.end) continue;
            auto &small = blocks[count];
            if (mid - block.first <= block.end - mid) {
                small = {block.first, mid};
                block.first = mid;
            } else {
                small = {mid, block.end};
                block.end = mid;
            }
            for (int k = small.first; k < small.end; ++k)
                cls[order[k]] = count;
            ++count;
        }
    }

    // First representatives in reachable BFS order give canonical names.
    // Write the quotient in place, always at or before the current row.
    std::vector<int> id(count, -1);
    int size = 0;
    for (int c : cls)
        if (id[c] < 0) id[c] = size++;
    int written = 0;
    for (int s = 0; s < n; ++s) {
        if (id[cls[s]] != written) continue;
        for (int b = 0; b < 2; ++b)
            table[3*written+b] = id[cls[table[3*s+b]]];
        table[3*written+2] = table[3*s+2];
        ++written;
    }
    return written;
}
}  // namespace oel_normalize

// Output storage must hold limit rows and limit moves. A negative return
// marks a size overflow (-1) or an invalid call (-2).
extern "C" int norm(int no, const int *obs, int n, const int *raw,
                    int limit, int *joint, int *moves, int *peak) {
    if (no > limit || n > limit) return -1;
    if (no < 1 || n < 1 || !obs || !raw || !joint || !moves || !peak) return -2;
    try {
        int vertices = 0;
        int total = oel_normalize::reachable<true>(
            no, obs, n, raw, 0, limit, joint, moves, vertices);
        if (total < 0) return total;
        *peak = std::max({no, n, total});
        return oel_normalize::minimize(total, joint, vertices);
    } catch (const std::bad_alloc &) {
        return -1;
    }
}

extern "C" int joinraw(int n, const int *left, int m, const int *right,
                       int width, int limit, int *raw) {
    if (limit < 1) return -1;
    if (n < 1 || m < 1 || width < 1 || !left || !right || !raw) return -2;
    try {
        int unused = 0;
        return oel_normalize::reachable<false>(
            n, left, m, right, width, limit, raw, nullptr, unused);
    } catch (const std::bad_alloc &) {
        return -1;
    }
}
#endif
