// Exact two-block census for the shortcut Collatz map. C++17, standard library.
// clang++ -std=c++17 -O3 CollatzSecondBlock.cpp -o /tmp/second-block
// /tmp/second-block 4 22
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Count = std::uint16_t;

// Each low w-bit residue gives the affine map x -> 3^s (x >> w) + base.
// Unsigned overflow is harmless: after j steps the low 64-j bits are
// exact, and we need just 2k <= 60 bits of initial precision.
struct Entry { unsigned mul, base, odds; };
constexpr unsigned W = 10;
static std::array<Entry, (2 << W)> lookup;

static void prepare() {
    for (unsigned w = 1; w <= W; ++w) {
        for (unsigned i = 0; i < (1u << w); ++i) {
            unsigned x = i, m = 1, s = 0;
            for (unsigned j = 0; j < w; ++j) {
                if (x & 1) { ++s; m *= 3; x = 3 * x + 1; }
                x >>= 1;
            }
            lookup[(1u << w) + i] = {m, x, s};
        }
    }
}

static unsigned advance(U &x, unsigned k) {
    unsigned s = 0;
    while (k) {
        unsigned w = std::min(k, W), width = 1u << w;
        auto e = lookup[width + (x & (width - 1))];
        x = e.mul * (x >> w) + e.base;
        s += e.odds;
        k -= w;
    }
    return s;
}

static void add(Count &c) {
    if (c == UINT16_MAX) throw std::overflow_error("histogram bin exceeds uint16");
    ++c;
}

// At time r only exponents r..r+k can still occur as r+s. A collision
// with the same r+s is an exact merger, since 0 <= B_k < 3^k < 2^(2k).
struct Group {
    unsigned exponent = 0, size = 0;
    std::array<unsigned, 31> residues{};
    unsigned prior(unsigned n, unsigned a) {
        if (exponent != n) { exponent = n; size = 0; }
        unsigned hits = 0;
        for (unsigned j = 0; j < size; ++j) hits += residues[j] == a;
        residues[size++] = a;
        return hits;
    }
};

static U pow3(U n) {
    U base = 3, result = 1;
    while (n) {
        if (n & 1) result *= base;
        base *= base;
        n >>= 1;
    }
    return result;
}

static void census(unsigned k, bool hard) {
    const unsigned N = 1u << k;
    std::vector<Count> bins(N);
    std::array<Group, 31> groups{};
    // Store x = 3^r in the ordinary family, x = 9^(3^M) in the hard one.
    // In the latter, stepping M by one just cubes x. Exponents can be
    // reduced mod 2^64 since the order of 3 mod 2^64 divides 2^64.
    const U start = hard ? pow3(2 * pow3(N)) : pow3(N);
    auto next = [hard](U x) -> U { return hard ? x * x * x : 3 * x; };
    auto power = [hard](U x) -> U { return hard ? 3 * x : x; };
    U x = start, aligned = N;
    for (unsigned r = N; r < 2*N; ++r, x = next(x)) {
        U y = power(x) - 1;
        unsigned s = advance(y, k), a = y & (N - 1);
        add(bins[a]);
        // In the hard family distinct exponents are more than k apart.
        if (!hard) aligned += 2 * groups[(r+s) % (k+1)].prior(r+s, a);
    }
    U energy = 0, occupied = 0, maximum = 0, odds = 0, high = 0;
    for (unsigned a = 0; a < N; ++a) {
        U m = bins[a];
        if (!m) continue;
        energy += m*m;
        maximum = std::max(maximum, m);
        ++occupied;
        U y = a;
        unsigned t = advance(y, k);
        odds += t*m;
        high += (20*t > 11*k) * m;
    }
    std::fill(bins.begin(), bins.end(), 0);
    x = start;
    for (unsigned r = N; r < 2*N; ++r, x = next(x))
        add(bins[(power(x) >> k) & (N-1)]);
    U raw = 0;
    for (U m : bins) raw += m*m;
    std::cout << (hard ? "hard" : "ordinary") << ',' << k << ',' << N << ','
              << energy << ',' << aligned << ','
              << energy-aligned << ',' << occupied << ',' << maximum << ','
              << raw << ',' << odds << ',' << high << std::endl;
}

int main(int argc, char **argv) {
    int lo = argc > 1 ? std::atoi(argv[1]) : 4;
    int hi = argc > 2 ? std::atoi(argv[2]) : 22;
    if (argc > 3 || lo < 1 || hi < lo || hi > 30) {
        std::cerr << "Usage: second-block [first_k [last_k]], 1 <= first_k <= last_k <= 30\n";
        return 2;
    }
    prepare();
    std::cout << "family,k,N,energy,aligned,unaligned,occupied,max_bin,middle_energy,"
                 "total_second_odds,over_55_percent\n";
    for (int k = lo; k <= hi; ++k) {
        census(k, false);
        census(k, true);
    }
}
