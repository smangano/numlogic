// Independent exact replay of the two long-period lattice searches.
// No floating point, GMP, source generated tables or data from the search
// being checked enter the traversal. The result files are comparison targets.
//
// g++ -O3 -std=c++17 -fopenmp LatticeLongExact.cpp -o /tmp/long-exact
// OMP_NUM_THREADS=24 /tmp/long-exact 11 19 LatticeLongSearch-*.result
// Without OpenMP, compile without -fopenmp for serial execution.
//
// See notes/lattice-2465.md for the two reductions. This checks the part
// at a *fixed* active count, using the height-maximizing phase only.
// The active counts themselves are a separate theorem.

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = std::uint64_t;
using Wide = unsigned __int128;
using Support = std::vector<Word>;
using Digits = std::vector<std::uint32_t>;

struct Parameters {
    int q, a, limit;
    unsigned minOdd;
};

void require(bool ok, const std::string& message) {
    if (!ok) throw std::runtime_error(message);
}

// Schoolbook multiplication in base 2^32. A product plus a previous digit
// and carry fits in 64 bits. All digit strings run least significant first.
void multiply(Digits& x, Wide f) {
    Digits product(x.size() + 4);
    for (int j = 0; f; ++j, f >>= 32) {
        const Word digit = static_cast<std::uint32_t>(f);
        Word carry = 0;
        for (std::size_t i = 0; i < x.size(); ++i) {
            const Word z = x[i] * digit + product[i+j] + carry;
            product[i+j] = static_cast<std::uint32_t>(z);
            carry = z >> 32;
        }
        product[x.size()+j] = static_cast<std::uint32_t>(carry);
    }
    while (product.size() > 1 && !product.back()) product.pop_back();
    x.swap(product);
}

// Decide u^a <= v^a * 2^s. Used only in preprocessing.
bool below(Wide u, Wide v, int a, int s) {
    Digits x{1}, y{1};
    for (int j = 0; j < a; ++j) {
        multiply(x, u);
        multiply(y, v);
    }
    while (s >= 64) {
        multiply(y, Wide(1) << 64);
        s -= 64;
    }
    if (s) multiply(y, Wide(1) << s);
    if (x.size() != y.size()) return x.size() < y.size();
    return !std::lexicographical_compare(y.rbegin(), y.rend(), x.rbegin(), x.rend());
}

Parameters parameters(int q) {
    // All supported cases have q <= 103 and a <= 65.
    require(q == 11 || q == 19 || q == 84 || q == 103, "unsupported length");
    Wide three = 1, two = Wide(1) << q;
    int a = 0;
    while (three <= two) {
        three *= 3;
        ++a;
    }
    Wide den = three - two;
    // At the first A, a possible maximum x has (3x-1)^a <= x^a * 2^q.
    int limit = 1;
    while (below(3*(limit+1)-1, limit+1, a, q)) ++limit;
    const unsigned floor = static_cast<unsigned>((three/3 + den - 1) / den);
    require(limit < 10000 && a <= 65, "range check");
    return {q, a, limit, floor};
}

// T[b][m] = floor(m * 2^(q*b/a)). The upper bound on y at time t
// implies 2^t*y <= m*3^b < 2^118 even at q=103, so the *comparison*
// at a node fits in 128 bits. Exponentiation in below() is arbitrary size.
using Table = std::vector<std::vector<Wide>>;
Table thresholds(Parameters p) {
    Table table(p.a+1, std::vector<Wide>(p.limit+1));
    constexpr int precision = 24;
    const Word scale = Word(1) << precision;
    for (int b = 0; b <= p.a; ++b) {
        const int shift = p.q * b;
        // Compute F = floor(2^precision * 2^(shift/a)) by exact bit tests.
        Wide f = 0;
        for (int bit = precision + shift/p.a; bit >= 0; --bit) {
            const Wide next = f | (Wide(1) << bit);
            if (below(next, 1, p.a, shift + precision*p.a)) f = next;
        }
        for (int m = 1; m <= p.limit; ++m) {
            // The interval [m*F, m*(F+1)) / scale has width < 1.
            // Multiply the two parts separately to keep products in range.
            const Word low = Word(f & (scale-1)) * m;
            Wide value = (f >> precision)*m + (low >> precision);
            if ((low & (scale-1)) + m >= scale &&
                below(value+1, m, p.a, shift)) ++value;
            table[b][m] = value;
        }
    }
    return table;
}

struct Row {
    Wide witnesses;
    Word y;
    int x;
    bool eligible;
};
using Rows = std::vector<Row>;
struct Job {
    int depth, active;
    Rows rows;
};

struct Results {
    std::array<Word, 104> depth{};
    Word leaves = 0, replayed = 0;
    std::set<Support> cycles;

    void merge(const Results& other) {
        for (std::size_t i = 0; i < depth.size(); ++i) depth[i] += other.depth[i];
        leaves += other.leaves;
        replayed += other.replayed;
        cycles.insert(other.cycles.begin(), other.cycles.end());
    }
};

class Worker {
    const Parameters p;
    const Table& T;
    // Each depth uses its own mutable scratch vector, with no sharing
    // between workers or siblings currently in progress.
    std::array<Rows, 104> buffers;

    void replay(const Rows& rows, unsigned chosen) {
        ++result.replayed;
        Support xs;
        for (int i = int(rows.size())-1; i >= 0; --i)
            if (chosen & (1u << i)) xs.push_back(rows[i].x);
        Support state = xs, least = xs;
        int active = 0;
        for (int t = 1; t <= p.q; ++t) {
            const bool up = std::any_of(state.begin(), state.end(),
                                        [](Word v) { return v & 1; });
            active += up;
            if (active > p.a || t-active > p.q-p.a) return;
            // With at most 65 active steps and all initial values below
            // 10000, 3*y stays below 3*10000*(3/2)^65 < 2^54.
            for (Word& v : state) v = (up ? 3*v : v) / 2;
            if (state == xs) {
                if (t == p.q) result.cycles.insert(least);
                return; // first return decides least period
            }
            if (state < least) least = state;
        }
    }

    // Largest label first. A subset's first selected label must remain
    // eligible. Subsets must account for every previous active tick.
    void select(const Rows& rows, const Wide* suffix, unsigned chosen,
                int i, Wide missing) {
        if (missing & ~suffix[i]) return;
        if (i == int(rows.size())) {
            if (chosen) replay(rows, chosen);
            return;
        }
        if (chosen || rows[i].eligible)
            select(rows, suffix, chosen | (1u << i), i+1,
                   missing & ~rows[i].witnesses);
        select(rows, suffix, chosen, i+1, missing);
    }

    // Keep rows in descending initial order, so every retained row is at
    // most the first surviving potential maximum. Even steps preserve H.
    template<bool active>
    bool step(const Rows& rows, int t, int b, Rows& out) {
        out.clear();
        const Wide* limit = T[b + int(active)].data();
        Wide covered = 0;
        const Wide bit = Wide(1) << b;
        for (const Row& r : rows) {
            const bool odd = r.y & 1;
            if (odd && (!active || r.y < p.minOdd)) continue;
            const Word y = (active ? 3*r.y : r.y) / 2;
            const bool can = r.eligible &&
                (!active || (Wide(y) << (t+1)) <= limit[r.x]);
            if (!can && out.empty()) continue;
            const Wide mask = r.witnesses | (odd ? bit : 0);
            covered |= mask;
            out.push_back({mask, y, r.x, can});
        }
        return !out.empty() && covered == (Wide(1) << (b + int(active))) - 1;
    }

public:
    Results result;
    Worker(Parameters p, const Table& table) : p(p), T(table) {}

    void visit(const Rows& rows, int t, int b, std::vector<Job>* jobs) {
        if (jobs && t == 18) {
            jobs->push_back({t, b, rows});
            return; // this node is counted by its worker
        }
        ++result.depth[t];
        if (rows.size() <= 6 || t == p.q) {
            ++result.leaves;
            Rows returning;
            if (t == p.q) {
                for (const auto& r : rows)
                    if (r.y == Word(r.x)) returning.push_back(r);
            }
            const Rows& candidates = t == p.q ? returning : rows;
            if (candidates.size() > 20)
                throw std::runtime_error("unresolved terminal support");
            Wide suffix[21];
            suffix[candidates.size()] = 0;
            for (int i = int(candidates.size())-1; i >= 0; --i)
                suffix[i] = suffix[i+1] | candidates[i].witnesses;
            select(candidates, suffix, 0, 0, (Wide(1) << b) - 1);
            return;
        }
        Rows& child = buffers[t+1];
        if (b < p.a && step<true>(rows, t, b, child))
            visit(child, t+1, b+1, jobs);
        if (t > 0 && t-b < p.q-p.a && step<false>(rows, t, b, child))
            visit(child, t+1, b, jobs);
    }
};

Results search(Parameters p) {
    const Table T = thresholds(p);
    Worker root(p, T);
    Rows rows;
    for (int x = p.limit; x > 0; --x) rows.push_back({0, Word(x), x, true});
    std::vector<Job> jobs;
    root.visit(rows, 0, 0, &jobs);
    std::cout << "q=" << p.q << " a=" << p.a << " limit=" << p.limit
              << " minOdd=" << p.minOdd << " jobs=" << jobs.size() << std::endl;
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        Worker worker(p, T);
#ifdef _OPENMP
#pragma omp for schedule(dynamic, 1)
#endif
        for (int j = 0; j < int(jobs.size()); ++j)
            worker.visit(jobs[j].rows, jobs[j].depth, jobs[j].active, nullptr);
#ifdef _OPENMP
#pragma omp critical
#endif
        root.result.merge(worker.result);
    }
    return root.result;
}

void print(const Results& result) {
    Word nodes = 0;
    for (Word v : result.depth) nodes += v;
    std::cout << "nodes=" << nodes << " leaves=" << result.leaves
              << " replayed=" << result.replayed << " cycles=" << result.cycles.size()
              << '\n';
    for (const auto& xs : result.cycles) {
        std::cout << " ";
        for (Word v : xs) std::cout << ' ' << v;
        std::cout << '\n';
    }
}

// The input cannot supply any bounds, branch choices, or arithmetic data.
// Recompute the whole tree, then compare every depth and every representative.
void check(const std::string& arg) {
    if (arg == "11" || arg == "19") {
        const Results result = search(parameters(std::stoi(arg)));
        print(result);
        std::vector<int> counts(6);
        for (const auto& xs : result.cycles) ++counts.at(xs.size());
        require(counts == (arg == "11" ? std::vector<int>{0,1,1,0,0,0}
                                        : std::vector<int>{0,0,15,13,4,1}),
                "failed short-period control");
        return;
    }
    std::ifstream input(arg);
    std::string header, line;
    require(bool(std::getline(input, header)), "cannot read " + arg);
    auto field = header.find("q=");
    require(field != std::string::npos, "missing q");
    const Parameters p = parameters(std::stoi(header.substr(field+2)));
    require(p.q == 84 || p.q == 103, "expected a long-period result");
    require(header.find("a=" + std::to_string(p.a) + " ") != std::string::npos,
            "unexpected a");
    const Results result = search(p);
    print(result);
    bool complete = false, depths = false, reading = false;
    std::set<Support> supplied;
    while (std::getline(input, line)) {
        if (reading) {
            std::istringstream row(line);
            Word y;
            Support xs;
            while (row >> y) xs.push_back(y);
            require(row.eof() && !xs.empty() && supplied.insert(xs).second,
                    "invalid or duplicate representative");
        } else if (line.find("status: COMPLETE,") == 0) {
            complete = true;
        } else if (line.find("nodes by depth:") == 0) {
            std::istringstream in(line.substr(line.find(':')+1));
            Word nodes;
            for (int i = 0; i <= p.q; ++i)
                require((in >> nodes) && nodes == result.depth[i],
                        "node count mismatch at depth " + std::to_string(i));
            require(!(in >> nodes) && in.eof(), "trailing depth data");
            depths = true;
        } else if (line.find("canonical representatives") == 0) {
            reading = true;
        }
    }
    require(complete && depths && reading && supplied == result.cycles,
            "incomplete report or representative mismatch");
    std::cout << "Verified all depths and representatives for " << arg << std::endl;
}
} // namespace

int main(int argc, char** argv) {
    try {
        require(argc > 1, "supply 11, 19 or one or more .result files");
        for (int i = 1; i < argc; ++i) check(argv[i]);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
