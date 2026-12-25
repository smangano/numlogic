// Exhaustive padded columns and whole-integer extension tests on 20358.
// c++ -std=c++17 -O3 experiments/SmallMachine20358.cpp -o /tmp/e20358 && /tmp/e20358
// Uses the parallel prefix XOR idea of Claude's review/checks/three-bits/e3.c.
// Each signature here is four actual integers, with no hashing.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <vector>

using Word = std::uint32_t;
using Value = std::uint64_t;
using Wide = __uint128_t;
constexpr int limit = 31;
constexpr int witnessDepth = 3;
// Each tick adds at most one bit after dropping the first output.
// The direct check also needs room for that first bit.
static_assert(2 * (limit + witnessDepth) + 1 <= 128);
static_assert(2 * limit + 2 <= 64 && limit < 32);

struct Column {
    Word B = 0, C = 0;
    bool operator==(const Column& w) const { return B == w.B && C == w.C; }

    // One bit through all scanners in time order. B,C flip the bit.
    // At position i the incoming bit is the initial bit XOR the parity
    // of marks before i. A on 1 and either C give B. B on 1 gives C.
    Word feed(int n, Word bit) {
        Word mask = (Word(1) << n) - 1;
        Word marks = B | C;
        Word flips = marks;
        for (int k = 1; k < 32; k *= 2) flips ^= flips << k;
        Word incoming = ((flips << 1) ^ (0u - bit)) & mask;
        Word nextB = (~marks & incoming) | C;
        C = B & incoming;
        B = nextB;
        return n == 0 ? bit : bit ^ ((flips >> (n-1)) & 1);
    }

    Column child(int n, Word bit) const {
        Column w = *this;
        Word out = w.feed(n, bit);
        w.B |= out << n;  // The fresh A reads the bit left at the cut.
        return w;
    }

    Value response(int n, Word t) const {
        Column w = *this;
        Value y = 0;
        for (int i = 0; t || w.B || w.C; ++i) {
            if (i >= 64) throw std::overflow_error("unfinished scanner");
            y |= Value(w.feed(n, t & 1)) << i;
            t >>= 1;
        }
        return y;
    }
};

struct Input {
    Column col;
    Word seed;
};
struct Signature {
    std::array<Value, 4> y;
    Column col;
    Word seed;
};

// Independently decode the integer table and apply complete ticks.
Wide tick(Wide x) {
    Word q = 0;
    Wide out = 0;
    for (int i = 0; q || x; ++i, x >>= 1) {
        if (i >= 128) throw std::overflow_error("unfinished direct tick");
        Word digit = 20358;
        for (Word j = 0; j < 2*q + (x & 1); ++j) digit /= 6;
        digit %= 6;
        out |= Wide(digit % 2) << i;
        q = digit / 2;
    }
    return out >> 1;
}

Value run(Wide x, int n) {
    for (int i = 0; i < n; ++i) x = tick(x);
    if (x >> 64) throw std::overflow_error("response too large");
    return Value(x);
}

// Include the last differing letter. Reverse the child whose bit
// immediately after this letter is zero. Keep all parent prefixes
// avoiding CC and CBA, even ones that may be unreachable.
struct Candidate {
    Word bit;
    Value zero, one;
};

int letter(Column w, int i) {
    return int((w.B >> i) & 1) + 2*int((w.C >> i) & 1);
}

void parents(Column child, int m, int i, Word held, Column p, std::vector<Candidate>& out) {
    if (i < 0) {
        auto check = p;
        if (check.feed(m, held) || !(check == child))
            throw std::logic_error("wrong predecessor");
        auto other = p;
        if (!other.feed(m, held ^ 1)) throw std::logic_error("wrong sibling bit");
        out.push_back({held, other.response(m,0), other.response(m,1)});
        return;
    }
    for (int q=0; q<3; ++q) {
        // With a fixed outgoing bit, the incoming bit is determined by q.
        Word incoming = held ^ Word(q != 0);
        int sent = q==0 ? int(incoming) : q==1 ? 2*int(incoming) : 1;
        if (sent != letter(child,i)) continue;
        if (q==2 && i+1<m && (letter(p,i+1)==2 ||
            (i+2<m && letter(p,i+1)==1 && letter(p,i+2)==0))) continue;
        Column next = p;
        if (q==1) next.B |= Word(1) << i;
        if (q==2) next.C |= Word(1) << i;
        parents(child,m,i-1,incoming,next,out);
    }
}

struct Screen {
    std::size_t pairs=0, cbb=0, linked=0, exact=0;
    int maxBits=0;
    void inspect(Column a, Column b) {
        ++pairs;
        Word delta = (a.B ^ b.B) | (a.C ^ b.C);
        int m = 0;
        while (delta) { ++m; delta >>= 1; }
        Word mask = (Word(1)<<m)-1;  // Cancel the longest common ending.
        auto trim = [mask](Column w){ return Column{w.B & mask,w.C & mask}; };
        a=trim(a);
        b=trim(b);
        auto blocked = [m](Column w) {
            return m>=3 && letter(w,m-3)==2 && letter(w,m-2)==1 && letter(w,m-1)==1;
        };
        if (blocked(a) || blocked(b)) { ++cbb; return; }
        std::vector<Candidate> left,right;
        parents(a,m,m-1,0,{},left);
        parents(b,m,m-1,0,{},right);
        bool viable=false, tie=false;
        for (auto u:left) for (auto v:right) {
            if (u.bit != v.bit) continue;
            viable = true;
            Value diff=(u.zero^v.zero)|(u.one^v.one);
            if (!diff) { tie=true; continue; }
            int bits=1;  // Low bits needed to see at least one difference.
            while (!(diff & 1)) {++bits; diff >>= 1;}
            maxBits=std::max(maxBits,bits);
        }
        linked+=viable;
        exact+=tie;
    }
};

int main() {
    for (int j=0; j<=1; ++j)
        for (int t=0; t<(1<<j); ++t)
            if (run(2+32*t,5+j) != run(6+32*t,5+j))
                throw std::logic_error("expected one-bit tie");
    if (run(66,7) != 444 || run(70,7) != 581)
        throw std::logic_error("expected two-bit split");
    std::vector<Input> words(1);
    std::cout << "width columns E0 E1 E2 pairs CBB linked maxBits unresolved\n";
    for (int n = 1; n <= limit; ++n) {
        std::vector<Input> more;
        more.reserve(2*words.size());
        for (auto a : words)
            for (Word b : {0u,1u})
                more.push_back({a.col.child(n-1, b), a.seed | (b << (n-1))});
        std::sort(more.begin(), more.end(), [](const Input& a, const Input& b) {
            return std::tie(a.col.B,a.col.C,a.seed) < std::tie(b.col.B,b.col.C,b.seed);
        });
        more.erase(std::unique(more.begin(), more.end(),
            [](const Input& a, const Input& b) {return a.col == b.col;}), more.end());
        words = std::move(more);
        std::vector<Signature> keys;
        keys.reserve(words.size());
        for (auto a : words) {
            Signature key{{},a.col,a.seed};
            for (Word t = 0; t < 4; ++t) {
                Value y = a.col.response(n,t);
                if ((n <= 12 || keys.size() % 8192 == 0) &&
                    y != run(a.seed + (Value(t) << n),n))
                    throw std::logic_error("column disagrees with direct ticks");
                key.y[t] = y;
            }
            keys.push_back(key);
        }
        std::sort(keys.begin(), keys.end(), [](const Signature& a, const Signature& b) {
            return std::tie(a.y,a.seed) < std::tie(b.y,b.seed);
        });
        std::size_t e0 = 1, e1 = 1, e2 = 1;
        for (std::size_t i = 1; i < keys.size(); ++i) {
            auto& a = keys[i-1].y;
            auto& b = keys[i].y;
            e0 += a[0] != b[0];
            e1 += a[0] != b[0] || a[1] != b[1];
            e2 += a != b;
        }
        Screen screen;
        for (std::size_t i=0; i<keys.size(); ++i) {
            for (std::size_t j=i+1; j<keys.size(); ++j) {
                if (keys[i].y[0]!=keys[j].y[0] || keys[i].y[1]!=keys[j].y[1]) break;
                screen.inspect(keys[i].col,keys[j].col);
            }
        }
        std::cout << n << ' ' << words.size() << ' ' << e0 << ' ' << e1 << ' ' << e2
                  << ' ' << screen.pairs << ' ' << screen.cbb << ' ' << screen.linked
                  << ' ' << screen.maxBits << ' ' << screen.exact << std::endl;
        if (e2 == keys.size()) continue;
        for (std::size_t i = 1; i < keys.size(); ++i) {
            if (keys[i-1].y != keys[i].y) continue;
            Value x = keys[i-1].seed, z = keys[i].seed;
            std::cout << "two-bit tie " << x << " " << z << std::endl;
            for (int j = 0; j <= witnessDepth; ++j)
                for (Value t = 0; t < (Value(1) << j); ++t) {
                    Value a = run(x + (t << n), n+j), b = run(z + (t << n), n+j);
                    if (a == b) continue;
                    if (j <= 2) throw std::logic_error("false tie");
                    std::cout << "split j=" << j << " t=" << t << " outputs " << a << ' ' << b << std::endl;
                    return 0;
                }
        }
        throw std::logic_error("unresolved column collision");
    }
}
