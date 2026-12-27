// Independent literal closure check for 1494 at N = 14 and cut 6.
// c++ -O3 -std=c++17 check_pairs.cpp -o /tmp/check_pairs && /tmp/check_pairs
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;

// Base-six digits as in lean/SmallMachineSlow.lean. The two zero wires
// at the end suffice for 1494. Drop the first emitted bit only after flushing.
Word tick(Word x) {
    static constexpr auto table = [] {
        std::array<unsigned, 6> digits{};
        unsigned code = 1494;
        for (auto& entry : digits) {
            entry = code % 6;
            code /= 6;
        }
        return digits;
    }();
    unsigned state = 0, position = 0;
    Word scan = 0;
    for (int tail = 0; tail < 2; x >>= 1) {
        if (!x) ++tail;
        const auto entry = table[2 * state + (x & 1)];
        scan |= Word(entry & 1) << position++;
        state = entry >> 1;
    }
    if (state) throw std::logic_error("incomplete flush");
    return scan >> 1;
}

int main() {
    constexpr Word starts = Word{1} << 14;
    constexpr Word tight = Word{1} << 19, loose = Word{1} << 29;
    std::unordered_set<Word> reached;
    std::array<std::vector<Word>, 64> by_low;
    for (Word seed = 0; seed < starts; ++seed) {
        for (Word x = seed; reached.insert(x).second; x = tick(x)) {
            if (x >= tight) throw std::logic_error("actual orbit above tight ceiling");
            by_low[x & 63].push_back(x);
        }
    }

    std::cout << "a,b,forced19,forced29\n";
    for (Word a = 0; a < 64; ++a) {
        for (Word b = a + 1; b < 64; ++b) {
            std::vector<Word> todo;
            std::unordered_set<Word> extra;
            bool forced19 = false, forced29 = false;
            auto visit = [&](Word x) {
                if (x >= tight) forced19 = true;
                if (x >= loose) forced29 = true;
                else if (!reached.count(x) && extra.insert(x).second) todo.push_back(x);
            };
            // Reached is already closed under the tick. Its only possible
            // outgoing edges are swaps of these two lows at unchanged high.
            const Word delta = a ^ b;
            for (Word x : by_low[a]) visit(x ^ delta);
            for (Word x : by_low[b]) visit(x ^ delta);
            for (std::size_t i = 0; i < todo.size() && !forced29; ++i) {
                const Word x = todo[i];
                visit(tick(x));
                if ((x & 63) == a || (x & 63) == b) visit(x ^ delta);
            }
            // A path to 29-bit overflow witnesses both failures. Otherwise
            // the completed closure decides each ceiling by its largest row.
            std::cout << a << ',' << b << ',' << forced19 << ',' << forced29 << '\n';
        }
    }
}
