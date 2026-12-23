// Full integer orbit of 13815 or 40374. Used by SmallMachineEntryPair.py.
// A line of input is a binary integer, most significant digit first.
// Output: first cycle entry, least period. An unresolved search gives -1 0.
#include <array>
#include <iostream>
#include <string>
#include <unordered_map>
#include <utility>

using Tape = std::string;  // little-endian bytes, no redundant high zeros
using Transition = std::pair<unsigned, unsigned>;  // next state, output
std::array<std::array<Transition, 256>, 3> block;

void init(int code) {
    Transition bit[3][2];
    for (auto &row : bit) {
        for (auto &x : row) {
            x = {(code % 6u) / 2, code % 2u};
            code /= 6;
        }
    }
    for (unsigned start = 0; start < 3; ++start)
        for (unsigned b = 0; b < 256; ++b) {
            unsigned q = start, y = 0;
            for (unsigned i = 0; i < 8; ++i) {
                auto [next, out] = bit[q][(b >> i) & 1];
                y |= out << i;
                q = next;
            }
            block[start][b] = {q, y};
        }
}

void step(Tape &x) {
    unsigned q = 0;
    // Both tables reach a silent state after at most two zero inputs.
    x.push_back(0);
    for (std::size_t i = 0; i < x.size(); ++i) {
        auto [next, out] = block[q][static_cast<unsigned char>(x[i])];
        if (i && (out & 1)) x[i - 1] |= 128;
        x[i] = static_cast<char>(out >> 1);
        q = next;
    }
    while (!x.empty() && !x.back()) x.pop_back();
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const int code = std::stoi(argv[1]);
    if (code != 13815 && code != 40374) return 2;
    init(code);
    for (auto &row : block) {
        unsigned q = row[0].first;
        if (block[q][0] != Transition{q, 0}) return 3;
    }
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::unordered_map<Tape, int> seen;
    std::string s;
    while (std::cin >> s) {
        if (s.find_first_not_of("01") != std::string::npos ||
            (s[0] == '0' && s != "0")) return 4;
        Tape x(s == "0" ? 0 : (s.size() + 7) / 8, 0);
        for (std::size_t i = 0; i < s.size(); ++i)
            if (s[s.size() - 1 - i] == '1') x[i / 8] |= 1u << (i % 8);
        seen.clear();
        int entry = -1, period = 0;
        for (int t = 0; t <= static_cast<int>(s.size()) + 64; ++t) {
            auto [it, fresh] = seen.emplace(x, t);  // full byte equality, including length
            if (!fresh) {
                entry = it->second;
                period = t - entry;
                break;
            }
            step(x);
        }
        std::cout << entry << ' ' << period << '\n';
    }
}
