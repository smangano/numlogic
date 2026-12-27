// A layered, low-bit-first decision graph for sets of c-bit padded rows.
// No skipped layers. Empty subgraphs use 0 at any height, terminal true is 1.
// Intern by exact pairs of child IDs, so a reachable node IS a profile.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Id = int;
using Key = uint64_t;
using Pair = array<Id, 2>;
using Layer = vector<Id>;
using Graph = vector<Layer>;
using Map = unordered_map<Key, Id>;

Key pack(Id a, Id b) {
    return (Key(a) << 32) | unsigned(b);
}

struct Node {
    Pair child{};
    Key size = 0;
    array<Id, 3> image = {-1, -1, -1};
    array<Id, 3> pre = {-1, -1, -1};
    Id tmp = 0;
    unsigned mark = 0;
};

struct Manager {
    int c;
    vector<Node> nodes{2};
    Map uniqueTable, unions, common;
    unsigned mark = 0;
    explicit Manager(int bits) : c(bits) {
        nodes[1].size = 1;
        for (int q : {0, 1, 2})
            nodes[0].image[q] = 0;
    }
    Id join(Id a, Id b) {
        if (!a && !b) return 0;
        if (nodes.size() >= 5000000) throw runtime_error("node budget exceeded");
        auto [it, fresh] = uniqueTable.try_emplace(pack(a, b), nodes.size());
        if (fresh) nodes.push_back({{a, b}, nodes[a].size + nodes[b].size});
        return it->second;
    }
    Id unite(Id x, Id y) {
        if (x > y) swap(x, y);
        if (x == 0 || x == y) return y;
        auto key = pack(x, y);
        if (auto u = unions.find(key); u != unions.end()) return u->second;
        auto [a, b] = nodes[x].child;
        auto [d, e] = nodes[y].child;
        Id z = join(unite(a, d), unite(b, e));
        unions[key] = z;
        return z;
    }
    // Inverse image of a suffix. The output has one extra bit from
    // flushing. With just that bit left, accept A on zero and C on one.
    // B would emit a second one beyond the ceiling.
    Id inverse(Id v, int q) {
        if (!v) return 0;
        Id z = nodes[v].pre[q];
        if (z >= 0) return z;
        auto [a, b] = nodes[v].child;
        if (a == 1 || b == 1) return nodes[v].pre[q] = (q == 0 ? a : (q == 2 ? b : 0));
        Id x = inverse(a, 0), y = inverse(b, (q + 1) % 3);
        Id u = q ? join(y, x) : join(x, y);
        return nodes[v].pre[q] = u;
    }
    Id preimage(Id s) {
        return join(inverse(s, 0), inverse(s, 1));
    }
    Id meet(Id x, Id y) {
        if (x > y) swap(x, y);
        if (x == y || x == 0) return x;
        Key key = pack(x, y);
        if (auto it = common.find(key); it != common.end()) return it->second;
        auto [a, b] = nodes[x].child;
        auto [d, e] = nodes[y].child;
        return common[key] = join(meet(a, d), meet(b, e));
    }
    // Image of the remaining input with its first output bit still present.
    // After the last padded bit, B emits two ones (overflow), C emits one.
    Id scan(Id x, int q) {
        if (auto z = nodes[x].image[q]; z >= 0) return z;
        Id z;
        if (x == 1) {
            if (q == 1) throw logic_error("true overflow");
            z = q == 0 ? join(1, 0) : join(0, 1);
        } else {
            auto ch = nodes[x].child;
            int flip = q != 0;
            z = join(scan(ch[flip], 0), scan(ch[1 - flip], (q + 1) % 3));
        }
        nodes[x].image[q] = z;
        return z;
    }
    Id image(Id root) {
        auto [a, b] = nodes[root].child;
        return unite(scan(a, 0), scan(b, 1));
    }
    Id close(Id root) {
        for (;;) {
            Id next = unite(root, image(root));
            if (next == root) return root;
            root = next;
        }
    }
    Id exact(int n) {
        Id s = 1;
        for (int i = c - 1; i >= 0; --i)
            s = join(s, i < n ? s : 0);
        return close(s);
    }
    Graph layers(Id root) {
        Graph g(c + 1);
        g[0].push_back(root);
        for (int d = 0; d < c; ++d) {
            ++mark;
            for (Id x : g[d])
                for (Id y : nodes[x].child)
                    if (nodes[y].mark != mark) {
                        nodes[y].mark = mark;
                        g[d + 1].push_back(y);
                    }
        }
        return g;
    }
    // Copy only the current set between search rounds to release trial graphs.
    Id copy(const Manager &old, Id x, vector<Id> &cache) {
        if (x < 2) return x;
        if (cache[x]) return cache[x];
        auto [a, b] = old.nodes[x].child;
        return cache[x] = join(copy(old, a, cache), copy(old, b, cache));
    }
    void collect(Id &root) {
        Manager m(c);
        vector<Id> cache(nodes.size());
        root = m.copy(*this, root, cache);
        *this = std::move(m);
    }
    void save(Id root, int n, const string &path) {
        auto g = layers(root);
        ofstream out(path);
        out.exceptions(ios::badbit | ios::failbit);
        out << "{\"n\":" << n << ",\"layers\":[";
        for (int d = 0; d < c; ++d) {
            out << (d ? ",\n[" : "[");
            for (size_t j = 0; j < g[d + 1].size(); ++j)
                nodes[g[d + 1][j]].tmp = j;
            for (Id x : g[d]) {
                auto [a, b] = nodes[x].child;
                out << (x == g[d][0] ? "[" : ",[") << (d == c - 1 ? a : nodes[a].tmp) << ','
                    << (d == c - 1 ? b : nodes[b].tmp) << ']';
            }
            out << ']';
        }
        out << "]}\n";
    }
};

struct Score {
    int peak = 0;
    long long area = 0;
    explicit Score(const Graph &g) {
        for (auto &l : g) {
            peak = max(peak, int(l.size()));
            area += l.size() * l.size();
        }
    }
    bool operator<(const Score &s) const {
        return tie(peak, area) < tie(s.peak, s.area);
    }
};

void describe(Manager &m, Id r, string tag) {
    Graph g = m.layers(r);
    cout << tag << ' ' << m.nodes[r].size << ' ' << Score(g).peak;
    for (auto &l : g)
        cout << ' ' << l.size();
    cout << endl;
}

// Schedule candidate pairs by symmetric difference. Do not intern all pairs.
Key distance(const Manager &m, Id x, Id y, Key cap) {
    if (x == y) return 0;
    if (!x || !y) return m.nodes[x + y].size;
    auto [a, b] = m.nodes[x].child;
    auto [d, e] = m.nodes[y].child;
    auto l = distance(m, a, d, cap);
    return l >= cap ? cap : l + distance(m, b, e, cap - l);
}
// Intersect the widened set with its full preimage until closed.
Id trim(Manager &m, Id root) {
    for (;;) {
        Id next = m.meet(root, m.preimage(root));
        if (next == root) return root;
        root = next;
    }
}
// First merge every profile at one cut. All low words can now use any
// observed high completion. Then take the largest closed subset of that
// envelope. The exact reachable set survives every deletion.
Id project(Manager &m, Id root, int n) {
    auto g = m.layers(root);
    Score best(g);
    Id saved = root;
    for (int k = 1; k <= n / 2 + 2; ++k) {
        Id h = 0;
        for (Id x : g[k])
            h = m.unite(h, x);
        for (int j = 0; j < k; ++j)
            h = m.join(h, h);
        Id v = trim(m, h);
        if (m.unite(root, v) != v || m.close(v) != v) throw logic_error("invalid projection");
        describe(m, v, "cut" + to_string(k));
        Score cost(m.layers(v));
        if (cost < best) {
            best = cost;
            saved = v;
        }
    }
    return saved;
}

// Build a cover one layer at a time. Each group has a required residual
// and a permitted residual. An incoming edge can share the same destination
// if the union of requirements fits in the intersection of permissions.
struct Cover {
    Manager &m;
    mt19937 rng;
    int mode;
    Map memo;
    bool inside(Id x, Id y) {
        if (!x || x == y) return true;
        if (m.nodes[x].size >= m.nodes[y].size) return false;
        Key k = pack(x, y);
        if (auto it = memo.find(k); it != memo.end()) return it->second;
        auto [a, b] = m.nodes[x].child;
        auto [c, d] = m.nodes[y].child;
        return memo[k] = inside(a, c) && inside(b, d);
    }
    vector<Id> go(vector<Pair> input, int depth) {
        if (depth == m.c) {
            vector<Id> leaves;
            for (auto [lo, hi] : input)
                leaves.push_back(lo);
            return leaves;
        }
        vector<Pair> groups, requests;
        vector<Id> group(input.size(), -1);
        vector<int> order(input.size());
        iota(order.begin(), order.end(), 0);
        for (int i = int(order.size()) - 1; i > 0; --i)
            swap(order[i], order[rng() % (i + 1)]);
        // Processing order: shuffled, largest required set first, or
        // least slack first. Modes 0..2 prefer close compatible groups
        // and 3..5 take the first compatible group.
        if (mode % 3 != 0)
            stable_sort(order.begin(), order.end(), [&](int i, int j) {
                auto [a, b] = input[i];
                auto [c, d] = input[j];
                return mode % 3 == 1 ? m.nodes[a].size > m.nodes[c].size
                                     : m.nodes[b].size - m.nodes[a].size <
                                           m.nodes[d].size - m.nodes[c].size;
            });
        // Prefer sharing an existing group with the same requirement,
        // but check compatibility again in case that group has grown.
        unordered_map<Id, int> named;
        for (int i : order) {
            auto [lo, hi] = input[i];
            if (!lo) continue;
            if (auto it = named.find(lo); it != named.end() && inside(groups[it->second][0], hi))
                group[i] = it->second;
            if (depth >= 2 && group[i] < 0) {
                Key cost = ~Key(0);
                for (int j = 0; j < int(groups.size()); ++j) {
                    auto [a, b] = groups[j];
                    if (!inside(lo, b) || !inside(a, hi)) continue;
                    Key d = distance(m, lo, a, cost);
                    if (d < cost) {
                        cost = d;
                        group[i] = j;
                    }
                    if (cost == 0 || mode >= 3) break;
                }
            }
            if (group[i] < 0) {
                group[i] = groups.size();
                groups.push_back(input[i]);
            } else {
                auto &[a, b] = groups[group[i]];
                a = m.unite(lo, a);
                b = m.meet(hi, b);
            }
            named[lo] = group[i];
        }
        for (auto [lo, hi] : groups)
            for (int b : {0, 1})
                requests.push_back({m.nodes[lo].child[b], m.nodes[hi].child[b]});
        auto children = go(std::move(requests), depth + 1);
        for (Id &i : group)
            i = i < 0 ? 0 : m.join(children[i * 2], children[i * 2 + 1]);
        return group;
    }
    Id apply(Id lo, Id hi) {
        Id z = go({{lo, hi}}, 0)[0];
        if (m.unite(z, lo) != z || m.meet(z, hi) != z) throw logic_error("invalid interval");
        return z;
    }
};

// Given a closed safe S containing R, two intervals need no repair.
//   S <= Z <= Pre(S)          implies F(Z) <= S <= Z.
//   R union F(S) <= Z <= S    implies F(Z) <= F(S) <= Z.
// For the wider interval [R union F(S), Pre(S)] test both directions of
// repair. Each repair is bounded below by R and above by Pre(S).
void improve(Manager &m, Id &root, int n, unsigned seed, bool both) {
    for (int i = 0; i < 16; ++i) {
        m.collect(root);
        const Id reached = m.exact(n), prior = root;
        const Id upper = m.preimage(prior), lower = m.unite(reached, m.image(prior));
        Score best(m.layers(prior));
        string decision;
        for (int mode = 0; mode < 6; mode++)
            for (int dir = 0; dir < (both ? 3 : 2); dir++) {
                Cover cv{m, mt19937(seed + 32 * i + mode), mode, {}};
                Id z = cv.apply(dir == 0 ? prior : lower, dir == 1 ? prior : upper);
                for (int repair = 0; repair < (dir == 2 ? 2 : 1); ++repair) {
                    Id x = repair ? trim(m, z) : m.close(z);
                    if (dir != 2 && x != z) throw logic_error("one-step interval failed");
                    Score cost(m.layers(x));
                    if (cost < best) {
                        best = cost;
                        root = x;
                        string moveName = dir == 0   ? "add"
                                          : dir == 1 ? "remove"
                                          : repair   ? "trim"
                                                     : "close";
                        decision = moveName + to_string(mode);
                    }
                }
            }
        if (root == prior) break;
        describe(m, root, decision);
    }
}

// Stricter control: at a cut replace A only by an EXISTING superset B.
// For every incoming prefix require B to be contained in the corresponding
// residual of Pre(S). Redirect the whole node, so earlier cuts cannot
// split. Later cuts see only previously existing nodes.
Id redirect(Manager &m, Id x, int k) {
    if (!x) return 0;
    if (m.nodes[x].mark == m.mark) return m.nodes[x].tmp;
    if (k == 0) return x;
    auto [a, b] = m.nodes[x].child;
    Id z = m.join(redirect(m, a, k - 1), redirect(m, b, k - 1));
    m.nodes[x].mark = m.mark;
    return m.nodes[x].tmp = z;
}

Id subsetPass(Manager &m, Id root) {
    auto g = m.layers(root);
    vector<Id> allow(m.nodes.size(), -1);
    allow[root] = m.preimage(root);
    for (int k = 0; k < m.c - 1; ++k)
        for (Id x : g[k])
            if (x) {
                // Intersection over all incoming prefixes commutes with restriction.
                for (int b : {0, 1}) {
                    Id y = m.nodes[x].child[b];
                    if (!y) continue;
                    Id p = m.nodes[allow[x]].child[b];
                    allow[y] = allow[y] == -1 ? p : m.meet(allow[y], p);
                }
            }
    Cover cv{m, mt19937(0), 0, {}};
    vector<int> cuts(m.c - 1);
    iota(cuts.begin(), cuts.end(), 1);
    stable_sort(cuts.begin(), cuts.end(),
                [&](int a, int b) { return g[a].size() > g[b].size(); });
    for (int k : cuts) {
        auto &ids = g[k];
        stable_sort(ids.begin(), ids.end(),
                    [&](Id x, Id y) { return m.nodes[x].size < m.nodes[y].size; });
        vector<bool> target(allow.size());
        ++m.mark;
        bool changed = false;
        for (Id x : ids)
            if (x && !target[x]) {
                for (Id y : ids)
                    if (x != y && cv.inside(x, y) && cv.inside(y, allow[x])) {
                        target[y] = true;
                        m.nodes[x].mark = m.mark;
                        m.nodes[x].tmp = y;
                        changed = true;
                        break;
                    }
            }
        if (changed) {
            Id result = redirect(m, root, k);
            auto h = m.layers(result);
            for (int d = 0; d <= m.c; ++d)
                if (h[d].size() > g[d].size()) throw logic_error("cut grew");
            if (m.close(result) != result || m.unite(root, result) != result)
                throw logic_error("invalid redirection");
            return result;
        }
    }
    return root;
}

int main(int argc, char **argv) {
    if (argc == 4 && string(argv[2]) == "subset") {
        int n = stoi(argv[1]);
        if (n < 14 || n > 20) throw invalid_argument("expected 14..20");
        Manager m(2 * n + 1);
        Id root = m.exact(n);
        describe(m, root, "baseline");
        for (;;) {
            Id next = subsetPass(m, root);
            if (root == next) break;
            root = next;
        }
        m.save(root, n, argv[3]);
        describe(m, root, "final");
        return 0;
    }
    if (argc != 6) throw invalid_argument("N exact|project single|both seed certificate.json");
    int n = stoi(argv[1]);
    string init = argv[2], policy = argv[3];
    if (n < 14 || n > 20 || (init != "exact" && init != "project") ||
        (policy != "single" && policy != "both"))
        throw invalid_argument("invalid pilot parameters");
    Manager m(2 * n + 1);
    Id root = m.exact(n);
    describe(m, root, "baseline");
    if (init == "project") root = project(m, root, n);
    describe(m, root, "initial");
    improve(m, root, n, stoul(argv[4]), policy == "both");
    if (m.close(root) != root || m.unite(m.exact(n), root) != root)
        throw logic_error("invalid result");
    m.save(root, n, argv[5]);
    describe(m, root, "final");
}
