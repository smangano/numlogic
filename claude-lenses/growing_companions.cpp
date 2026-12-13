// Exact binary-period counts and seeded uniform samples for the companion test.
// Build with a C++17 compiler and GMP, e.g. c++ -O3 -std=c++17 growing_companions.cpp -lgmpxx -lgmp -o guards
// Run "guards check", "guards exact 16 20 24 28", or "guards sample 10000 20261213 64 128 256".
// For sampling we restart the named generator at each horizon; the three rows share each draw.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

using U64 = std::uint64_t;
constexpr unsigned stride = 59049;
constexpr std::array<unsigned, 3> offsets = {9842, 29525, 49208};
using Counts = std::array<std::array<U64, 5>, 3>; // [r][one, two, growing, four, eight]

unsigned floor_log2(unsigned h) {
    unsigned j = 0;
    while (h >>= 1) ++j;
    return j;
}

struct ChunkEntry {
    U64 end = 0, multiplier = 1;
    unsigned odds = 0;
};

// If n = a + 2^s b, then T^s(n) = T^s(a) + 3^p b with the same odd count p.
struct Chunk {
    unsigned steps;
    U64 mask;
    std::vector<ChunkEntry> entries;

    explicit Chunk(unsigned s) : steps(s), mask((U64{1} << s) - 1), entries(mask + 1) {
        for (U64 a = 0; a <= mask; ++a) {
            auto& e = entries[a];
            e.end = a;
            for (unsigned j = 0; j < s; ++j) {
                if (e.end % 2) {
                    e.end = (3 * e.end + 1) / 2;
                    e.multiplier *= 3;
                    ++e.odds;
                } else {
                    e.end /= 2;
                }
            }
        }
    }
};

struct SmallState {
    U64 end;
    unsigned odds = 0;

    bool operator==(const SmallState& other) const {
        return end == other.end && odds == other.odds;
    }
    void advance(const Chunk& c) {
        const auto& e = c.entries[end & c.mask];
        end = (end >> c.steps) * e.multiplier + e.end;
        odds += e.odds;
    }
};

struct BigState {
    mpz_class end;
    unsigned odds = 0;

    bool operator==(const BigState& other) const {
        return end == other.end && odds == other.odds;
    }
    void advance(const Chunk& c) {
        const auto& e = c.entries[mpz_get_ui(end.get_mpz_t()) & c.mask];
        auto z = end.get_mpz_t();
        mpz_fdiv_q_2exp(z, z, c.steps);
        mpz_mul_ui(z, z, e.multiplier);
        mpz_add_ui(z, z, e.end);
        odds += e.odds;
    }
};

// A balanced meeting persists, so testing the endpoint suffices. For each
// target we record the index of the first guard giving its endpoint AND count.
void record(Counts& counts, unsigned r, unsigned first, unsigned guards) {
    counts[r][0] += first >= 1;
    counts[r][1] += first >= 2;
    counts[r][2] += first == guards;
    counts[r][3] += first >= 4;
    counts[r][4] += first >= 8;
}

Counts exact(unsigned h) {
    // For n < 2^h + 59049*5, T^h(n)+1 <= (3/2)^h(n+1) fits in 64 bits
    // throughout the supported range. Two 16-bit (or smaller) tables suffice.
    if (h < 2 || h > 32) throw std::invalid_argument("exact horizons must be 2..32");
    const unsigned guards = 1 + floor_log2(h);
    const U64 period = U64{1} << h, block = 1 << 20;
    Chunk first(h / 2), second(h - h / 2);
    Counts counts{};
    // x = 59049*b-1 permutes residues modulo 2^h. A common lift preserves
    // equal odd counts and changes equal endpoints by the same amount.
    for (U64 start = 0; start < period; start += block) {
        U64 size = std::min(block, period - start);
        U64 halo = stride * (guards - 1);
        std::vector<SmallState> states(size + halo);
        for (U64 i = 0; i < states.size(); ++i) {
            SmallState s{start + i};
            s.advance(first);
            s.advance(second);
            states[i] = s;
        }
        for (U64 i = 0; i < size; ++i) {
            for (unsigned r = 0; r < offsets.size(); ++r) {
                const auto& target = states[i + offsets[r]];
                unsigned j = 0;
                while (j < guards && !(states[i + stride * j] == target)) ++j;
                record(counts, r, j, guards);
            }
        }
    }
    return counts;
}

// Independent small-period control: enumerate actual b>=1, take single
// shortcuts, and check each pair for an earlier balanced meeting at every step.
Counts direct_control(unsigned h) {
    Counts counts{};
    const unsigned guards = 1 + floor_log2(h);
    for (U64 b = guards; b < guards + (U64{1} << h); ++b) {
        U64 x = stride * b - 1;
        for (unsigned r = 0; r < offsets.size(); ++r) {
            std::vector<bool> met(guards, false);
            for (unsigned j = 0; j < guards; ++j) {
                U64 y = x + offsets[r], z = x + stride * j;
                unsigned p = 0, q = 0;
                for (unsigned t = 0; t < h; ++t) {
                    p += y % 2;
                    q += z % 2;
                    y = y % 2 ? (3*y+1)/2 : y/2;
                    z = z % 2 ? (3*z+1)/2 : z/2;
                    if (p == q && y == z) { met[j] = true; break; }
                }
            }
            unsigned first = std::find(met.begin(), met.end(), true) - met.begin();
            record(counts, r, first, guards);
        }
    }
    return counts;
}

mpz_class uniform_residue(std::mt19937_64& rng, unsigned h) {
    std::vector<U64> words((h+63)/64);
    for (auto& w : words) w = rng();
    if (h % 64) words.back() &= (U64{1} << (h%64)) - 1;
    mpz_class result;
    mpz_import(result.get_mpz_t(), words.size(), -1, sizeof(U64), 0, 0, words.data());
    return result;
}

BigState fast_endpoint(const mpz_class& x, unsigned h, const Chunk& step, const Chunk& tail) {
    BigState s{x};
    for (unsigned t = 0; t < h / step.steps; ++t) s.advance(step);
    s.advance(tail);
    return s;
}

void selftest() {
    // H=20 is beyond the first positive meetings, so the independent check
    // tests both successes and failures over a full period of actual b values.
    const unsigned h = 20;
    auto direct = direct_control(h);
    if (direct != exact(h) || direct[0][0] == (U64{1} << h))
        throw std::runtime_error("full-period direct control failed");
    // Verify samplers that need more than one 64-bit word. Single shortcuts
    // serve as the reference for both the clock and endpoint.
    std::mt19937_64 rng(10163);
    Chunk step(12);
    for (unsigned horizon : {63U, 64U, 65U, 128U, 257U, 1024U}) {
        Chunk tail(horizon % 12);
        for (unsigned i = 0; i < 30; ++i) {
            mpz_class x = uniform_residue(rng, horizon);
            BigState slow{x};
            for (unsigned t = 0; t < horizon; ++t) {
                if (mpz_odd_p(slow.end.get_mpz_t())) {
                    slow.end = 3 * slow.end + 1;
                    ++slow.odds;
                }
                slow.end >>= 1;
            }
            if (!(slow == fast_endpoint(x, horizon, step, tail)))
                throw std::runtime_error("large-integer endpoint check failed");
        }
    }
    std::cout << "Direct full-period check and six large-integer endpoint checks passed.\n";
}

Counts sample(unsigned h, U64 draws, U64 seed) {
    if (h < 2 || h > 65536) throw std::invalid_argument("sample horizons must be 2..65536");
    const unsigned guards = 1 + floor_log2(h);
    // At most 3^12, which fits in the unsigned long accepted by GMP on both
    // 32-bit and 64-bit platforms.
    Chunk step(12), remainder(h % 12);
    std::mt19937_64 rng(seed);
    Counts counts{};
    for (U64 n = 0; n < draws; ++n) {
        mpz_class x = uniform_residue(rng, h);
        std::vector<BigState> ends;
        ends.reserve(guards);
        for (unsigned j = 0; j < guards; ++j) ends.push_back(fast_endpoint(x + stride*j, h, step, remainder));
        for (unsigned r = 0; r < offsets.size(); ++r) {
            const auto target = fast_endpoint(x + offsets[r], h, step, remainder);
            unsigned first = std::find(ends.begin(), ends.end(), target) - ends.begin();
            record(counts, r, first, guards);
        }
    }
    return counts;
}

template <class T>
T unsigned_argument(std::string_view text) {
    T result{};
    const char* end = text.data() + text.size();
    auto parsed = std::from_chars(text.data(), end, result);
    if (parsed.ec != std::errc{} || parsed.ptr != end)
        throw std::invalid_argument("expected an unsigned integer: " + std::string(text));
    return result;
}

int main(int argc, char** argv) {
    try {
        if (argc == 2 && std::string(argv[1]) == "check") { selftest(); return 0; }
        if (argc < 3) throw std::invalid_argument("use check, exact H..., or sample draws seed H...");
        std::string mode = argv[1];
        bool sampled = mode == "sample";
        if ((sampled && argc < 5) || (!sampled && mode != "exact"))
            throw std::invalid_argument("use check, exact H..., or sample draws seed H...");
        U64 draws = sampled ? unsigned_argument<U64>(argv[2]) : 0;
        U64 seed = sampled ? unsigned_argument<U64>(argv[3]) : 0;
        if (sampled && draws == 0) throw std::invalid_argument("draws must be positive");
        std::cout << "mode,H,r,guards,total,miss_one,miss_two,miss_growing,miss_four,miss_eight\n";
        for (int i = sampled ? 4 : 2; i < argc; ++i) {
            unsigned h = unsigned_argument<unsigned>(argv[i]);
            Counts counts = sampled ? sample(h, draws, seed) : exact(h);
            U64 total = sampled ? draws : U64{1} << h;
            const unsigned guards = 1 + floor_log2(h);
            for (unsigned r = 0; r < offsets.size(); ++r) {
                std::cout << mode << ',' << h << ',' << r << ',' << guards
                          << ',' << total << ',' << counts[r][0] << ',' << counts[r][1]
                          << ',' << counts[r][2] << ',';
                if (guards >= 4) std::cout << counts[r][3];
                std::cout << ',';
                if (guards >= 8) std::cout << counts[r][4];
                std::cout << '\n';
            }
            std::cout << std::flush;
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
