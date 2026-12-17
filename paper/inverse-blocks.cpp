// Exact short-block census. Compile with c++ -std=c++17 -O3 inverse-blocks.cpp.
// n is the base-two exponent, so each seed has n+1 bits.
// Walk the inverse tree inside a box. Unknown entries are never treated as
// misses. Follow their forward orbits, allowing excursions outside the box.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
constexpr unsigned cap = 1 << 20;

struct Tree {
    int sign;
    std::vector<int> dist;
    explicit Tree(int sign) : sign(sign), dist(cap + 1, -1) {
        std::vector<unsigned> queue{1};
        dist[1] = 0;
        for (unsigned i = 0; i < queue.size(); ++i) {
            unsigned y = queue[i];
            auto add = [&](unsigned x) {
                if (x && x <= cap && dist[x] < 0) {
                    dist[x] = dist[y] + 1;
                    queue.push_back(x);
                }
            };
            add(2*y);
            unsigned a = int(y) - sign;
            if (a % 6 == 3) add(a/3);
        }
    }
    bool fast(u128 x, int left, bool use_tree = true) const {
        while (left >= 0) {
            if (x == 1) return true;
            if (use_tree && x <= cap && dist[unsigned(x)] >= 0)
                return dist[unsigned(x)] <= left;
            if (x & 1) {
                if (x > (~u128(0) - 1)/3) throw std::overflow_error("orbit");
                x = (sign == 1 ? 3*x+1 : 3*x-1);
            } else x /= 2;
            --left;
        }
        return false;
    }
};

struct State {
    u64 x;
    unsigned odds;
    bool operator==(const State& y) const { return x == y.x && odds == y.odds; }
};

// n ≤ 26 and y+1 ≤ (3/2)^n * (x+1), so the intermediates fit in u64.
State endpoint(u64 x, int sign, int n) {
    unsigned odds = 0;
    for (int i = 0; i < n; ++i) {
        if (x & 1) {
            x = sign == 1 ? 3*x+1 : 3*x-1;
            ++odds;
        }
        x /= 2;
    }
    return {x, odds};
}

u64 eighth(u64 x) { x *= x; x *= x; return x*x; }

void census(const Tree &tree, int n) {
    int s = 0;
    while ((s+1)*(s+1) <= n) ++s;
    const unsigned H = 1u << s, X = 1u << n;
    u64 fast = 0, poor = 0, none = 0, all = 0, mixed = 0, central = 0, zero = 0, wrong = 0;
    const unsigned r = tree.sign == 1 ? 1 : H-1;
    for (unsigned a = X; a < 2*X; a += H) {
        const State z = endpoint(a,tree.sign,n);
        const State c = endpoint(a+r,tree.sign,n);
        const bool label = tree.fast(a+r,8*n);
        unsigned k = 0;
        for (unsigned x = a; x < a+H; ++x) {
            const State y = endpoint(x,tree.sign,n);
            const bool f = tree.fast(x,8*n);
            if ((n <= 16 || (x % 4093 == 0)) && tree.fast(x,8*n,false) != f)
                throw std::logic_error("inverse and forward disagree");
            if ((c == y) && label != f)
                throw std::logic_error("balanced clocks disagree");
            central += (c == y);
            zero += (z == y);
            wrong += (label != f);
            k += f;
        }
        fast += k;
        poor += (n*eighth(k) < eighth(H));
        none += (k == 0);
        all += (k == H);
        mixed += k*(H-k);
    }
    std::cout << tree.sign << ',' << n << ',' << X << ',' << H << ',' << X/H << ','
              << fast << ',' << poor << ',' << none << ',' << all << ',' << mixed << ','
              << central << ',' << zero << ',' << wrong << std::endl;
}

int main() {
    std::cout << "sign,n,seeds,H,blocks,fast,poor,empty,full,mixed_pairs,balanced_central,"
                 "balanced_zero,label_errors\n";
    for (int sign : {1,-1}) {
        const Tree tree(sign);
        for (int n : {8,12,16,20,24,25}) census(tree,n);
    }
}
