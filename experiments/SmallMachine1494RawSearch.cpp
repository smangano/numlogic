// Reproduce the search in notes/1494-record-tree.md. The early cutoff is
// heuristic. Lean checks the winning trace directly, without this program.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>

struct Block {
    std::uint16_t output;
    int next;
};

constexpr int ticks = 1536;
constexpr int trials = 2'000'000;
static Block table[3][65536];

static void initialize() {
    for (int q = 0; q < 3; ++q) {
        for (int x = 0; x < 65536; ++x) {
            int r = q;
            std::uint16_t output = 0;
            for (int i = 0; i < 16; ++i) {
                int b = ((x >> i) & 1) ^ (r != 0);
                output |= b << i;
                r = b ? (r + 1) % 3 : 0;
            }
            table[q][x] = {output, r};
        }
    }
}

int main() {
    initialize();
    std::mt19937_64 rng(1494);
    int best = 0;
    std::array<std::uint16_t, 4 + (2 * ticks + 15) / 16 + 1> x{};
    for (int i = 0; i < trials; ++i) {
        const std::uint64_t seed = rng() | 1;
        int size = 4;
        for (int j = 0; j < size; ++j) x[j] = seed >> (16 * j);
        int peak = 0;
        for (int t = 0; t <= ticks; ++t) {
            while (size && !x[size-1]) --size;
            assert(size); // The odd low bit survives every raw scan.
            int score = 16 * (size - 1) + std::bit_width(x[size-1]) - t;
            if (score < peak - 16) break;
            if (score > peak && t > best) {
                best = t;
                std::cout << t << ' ' << i << ' ' << seed << ' ' << score << '\n';
            }
            peak = std::max(peak, score);
            if (t == ticks) break;
            int q = 0;
            for (int j = 0; j < size; ++j) {
                const auto block = table[q][x[j]];
                x[j] = block.output;
                q = block.next;
            }
            if (q) x[size++] = q == 1 ? 3 : 1;
        }
    }
}
