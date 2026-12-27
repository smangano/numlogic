// Replay the cut counts of claude/review/checks/rigidity/profiles.cpp.
// Use exact child-ID pairs and include all cuts above the starting width.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using Word = std::uint64_t;
using Id = std::uint32_t;

Word tick(Word x) {
    Word y = 0;
    int q = 0;
    for (unsigned i = 0; x || q; ++i, x >>= 1) {
        if (i >= 64) throw std::overflow_error("output too long");
        const Word out = (x & 1) ^ (q != 0);
        y |= out << i;
        q = out ? (q + 1) % 3 : 0;
    }
    return y >> 1;
}

std::vector<Word> reached(int n) {
    std::unordered_set<Word> seen;
    seen.reserve(Word(2) << n);
    for (Word x = 0; x < (Word(1) << n); ++x) {
        for (Word y = x; seen.insert(y).second; y = tick(y)) {
            if (y >> (2*n+1)) throw std::runtime_error("real overflow");
        }
    }
    std::vector<Word> rows(seen.begin(), seen.end());
    std::sort(rows.begin(), rows.end());
    return rows;
}

void report(int n) {
    auto lows = reached(n);
    const int c = 2*n + 1;
    int peak = 0;
    for (Word x = lows.back(); x; x >>= 1) ++peak;
    std::cout << "N " << n << " rows " << lows.size() << " peak "
              << peak << " profiles 0.." << c << ':';
    std::vector<Id> ids(lows.size(), 1);
    std::vector<std::size_t> counts(c+1);
    // ID 1 means {0} at the top. Even here count the empty profile if present.
    counts[c] = 1 + (lows.size() < (Word(1) << c));
    for (int k = c-1; k >= 0; --k) {
        const Word bit = Word(1) << k;
        const std::size_t mid = std::lower_bound(lows.begin(), lows.end(), bit) - lows.begin();
        // The children of L have profiles for L and L + 2^k at cut k+1.
        // They determine the even and odd members of the profile at k exactly.
        // There can be at most one new ID per nonempty prefix.
        if (lows.size() > UINT32_MAX) throw std::overflow_error("too many IDs");
        std::unordered_map<Word, Id> names;
        std::vector<Word> next;
        std::vector<Id> nextIds;
        next.reserve(lows.size());
        nextIds.reserve(lows.size());
        // Merge sorted lists with bit k clear or set. ID 0 means an absent branch.
        for (std::size_t i = 0, j = mid; i < mid || j < lows.size();) {
            const Word a = i < mid ? lows[i] : bit;
            const Word b = j < lows.size() ? lows[j] - bit : bit;
            const Word l = std::min(a,b);
            const Word left = a == l ? ids[i++] : 0;
            const Word right = b == l ? ids[j++] : 0;
            const Word pair = (left << 32) | right;
            next.push_back(l);
            nextIds.push_back(names.try_emplace(pair, names.size()+1).first->second);
        }
        lows.swap(next);
        ids.swap(nextIds);
        counts[k] = names.size() + (lows.size() < bit);
    }
    for (auto v : counts) std::cout << ' ' << v;
    std::cout << std::endl;
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--pilot") {
        for (int n = 14; n <= 20; ++n) report(n);
        return 0;
    }
    if (argc != 1) throw std::invalid_argument("expected no options or --pilot");
    for (int n : {14,16,18,20,22}) report(n);
}
