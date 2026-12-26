// A294249 at n=47. S-Cassini-5895, 26 December 2026.
// Standard C++20, no input files. See README.md for the mathematical argument.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int P = 144, N = 47, cap = 469, scale = 1442;
#ifdef SECOND_RUN
constexpr int cutoff = 17;
#else
constexpr int cutoff = 14;
#endif
using Word = uint64_t;
constexpr Word bit(int i) { return Word(1) << i; }
void require(bool ok) {
    if (!ok)
        throw logic_error("checker invariant failed");
}
int dist(int a, int b) {
    int d = abs(a - b);
    return min(d, P - d);
}

// Full 144-bit keys for occupied lines and for edges on a single line.
struct Mask {
    Word a[3] = {};
    bool has(int i) const { return (a[i / 64] & bit(i % 64)) != 0; }
    void put(int i) { a[i / 64] |= bit(i % 64); }
    int newly(const Mask &m) const {
        return popcount(m.a[0] & ~a[0]) + popcount(m.a[1] & ~a[1]) + popcount(m.a[2] & ~a[2]);
    }
    Mask operator|(const Mask &m) const { return {a[0] | m.a[0], a[1] | m.a[1], a[2] | m.a[2]}; }
    bool operator==(const Mask &) const = default;
};
struct Hash {
    size_t operator()(const Mask &m) const {
        return (m.a[0] * 0x5d93eb7bdf14b5e3ULL) ^ (m.a[1] * 0x6230ef3b2ab3a117ULL) ^
               (m.a[2] * 0x4dbe22d9022a778fULL);
    }
};
Mask strip[N + 1][P];
int weight[73];
void prepare() {
    for (int k = 1; k <= N; ++k)
        for (int a = 0; a < P; ++a)
            for (int i = 0; i < k; ++i)
                strip[k][a].put((a + i) % P);
    int f[72], norm = 0;
    for (int i = 0; i < 72; ++i) {
        f[i] = clamp(18 - min(i, 72 - i), -12, 12);
        norm += f[i] * f[i];
    }
    require(norm == 4 * scale);
    for (int d = 0; d <= 72; ++d) {
        int sum = 0;
        for (int i = 0; i < 72; ++i) {
            int z = f[i] - f[(i + d) % 72];
            sum += z * z;
        }
        require(sum % 4 == 0);
        weight[d] = sum / 4;
    }
}

// A prefix has placed all squares larger than k. The first use of a line
// fixes its height. floorCost bounds the final projected cost from below.
// It stays zero in the auxiliary one-axis recursion.
struct Axis {
    Mask used;
    Word missing = bit(N + 1) - 2;
    int paid = 0, energy = 0, n = 0, floorCost = 0;
    unsigned char site[P] = {};
    void add(int a, int k) {
        if (used.has(a))
            return;
        require(n < P);
        for (int i = 0; i < n; ++i) {
            int d = dist(site[i], a);
            if (d <= N)
                missing &= ~bit(d);
            energy += weight[d];
        }
        used.put(a);
        site[n++] = a;
        paid += k;
    }
    // r fresh lines are required by a prospective choice at length k.
    int bound(int r, int k) const {
        int e = energy, q = n + r, total = paid;
        for (int d = k; d >= 1; --d) {
            if (missing & bit(d)) {
                e += weight[d];
                q = max(q, n + 1);
            }
            // Stopping at 16 can only weaken this bound.
            while (q < 16 && e > scale * q * q)
                ++q;
            total += q - n;
        }
        return max(floorCost, total);
    }
};

// Return min(F(used), b+1). A collision only evicts a cached result.
// A full 144-bit key must match even when reading a one-sided bound.
struct Memo {
    Mask key;
    int value = 0;
    bool exact = false;
};
#ifndef SECOND_RUN
constexpr size_t slots = (1u << 22) - 1;
Memo cache[slots];
#endif
uint64_t projectionCalls = 0;
int price(const Axis &s, int b) {
    ++projectionCalls;
    require(!s.floorCost && b >= 0);
    if (!s.missing)
        return 0;
    int k = bit_width(s.missing) - 1;
    if (k > b)
        return b + 1;
    int lo = s.bound(1, k) - s.paid;
    if (lo > b)
        return b + 1;
#ifndef SECOND_RUN
    Memo &row = cache[Hash()(s.used) % slots];
    if (row.key == s.used) {
        if (row.exact || row.value > b)
            return min(row.value, b + 1);
        lo = max(lo, row.value);
    }
#endif
    int best = b + 1;
    auto extend = [&](int a, int c, int cost) {
        if (cost >= best)
            return;
        Axis t = s;
        t.add(a, k);
        t.add(c, k);
        require(t.paid == s.paid + cost);
        best = min(best, cost + price(t, best - cost - 1));
    };
    // One old endpoint. Since k is missing the other endpoint is new.
    for (int i = 0; i < s.n && best > lo; ++i) {
        int a = s.site[i];
        extend(a, (a + k) % P, k);
        if (best > lo)
            extend(a, (a + P - k) % P, k);
    }
    // Neither endpoint was present.
    if (best > lo && s.bound(2, k) - s.paid < best)
        for (int a = 0; a < P && best > lo; ++a) {
            int c = (a + k) % P;
            if (!s.used.has(a) && !s.used.has(c))
                extend(a, c, 2 * k);
        }
#ifndef SECOND_RUN
    row = {s.used, best, best <= b};
#endif
    return best;
}

// graph[k+1] is indexed by the support BEFORE placing length k.
// Outgoing edges cover every start affordable for at least one history.
struct Edge {
    int start, tail;
};
struct Node {
    int least = 10000, tail = 10000;
    vector<Edge> edges;
};
unordered_map<Mask, Node, Hash> graph[N + 1];
bool canonical(int k, int a) { return k != 46 || a <= (1 + P - a) % P; }
void build(const Axis &s, int k, int more) {
    Node &v = graph[k + 1][s.used];
    if (s.paid >= v.least)
        return;
    v.least = s.paid;
    v.tail = more;
    v.edges.clear();
    if (k < cutoff)
        return;
    int floor[3] = {s.paid, s.bound(1, k), s.bound(2, k)};
    for (int a = 0; a < P; ++a) {
        if (!canonical(k, a))
            continue;
        int c = (a + k) % P;
        int r = (!s.used.has(a)) + (!s.used.has(c));
        if (floor[r] > cap)
            continue;
        Axis t = s;
        t.add(a, k);
        t.add(c, k);
        int tail = r ? price(t, cap - t.paid) : more;
        if (t.paid + tail > cap)
            continue;
        v.edges.push_back({a, tail});
        build(t, k - 1, tail);
        if (k == 46)
            cout << "x46 " << a << " minimum " << t.paid + tail << '\n';
    }
}

// A start either uses two old lines, one fresh line, or two fresh lines.
// If the last case is affordable, simply enumerate all 144 starts.
int starts(const Axis &s, int k, const int *lower, int budget, int *out) {
    if (lower[0] > budget)
        return 0;
    if (lower[2] <= budget) {
        for (int i = 0; i < P; ++i)
            out[i] = i;
        return P;
    }
    int n = 0;
    for (int i = 0; i < s.n; ++i) {
        int a = s.site[i], b = (a + P - k) % P;
        if (lower[1] <= budget || s.used.has((a + k) % P))
            out[n++] = a;
        if (lower[1] <= budget && !s.used.has(b))
            out[n++] = b;
    }
    require(n <= P);
    return n;
}

int xMoves(const Axis &s, int k, int budget, Edge *out) {
    int n = 0;
    if (k >= cutoff) {
        const Node &node = graph[k + 1].at(s.used);
        for (Edge e : node.edges) {
            int r = (!s.used.has(e.start)) + (!s.used.has((e.start + k) % P));
            int bound = max(s.floorCost, s.paid + k * r + e.tail);
            if (bound <= budget)
                out[n++] = {e.start, bound};
        }
    } else {
        int lower[3] = {s.bound(0, k), s.bound(1, k), s.bound(2, k)};
        int a[P];
        int count = starts(s, k, lower, budget, a);
        for (int j = 0; j < count; ++j) {
            Axis t = s;
            t.add(a[j], k);
            t.add((a[j] + k) % P, k);
            int bound = t.bound(0, k - 1);
            if (bound <= budget)
                out[n++] = {a[j], bound};
        }
    }
    return n;
}

// Vertical and horizontal line contents. Only four masks change at a step.
Mask vertical[P], horizontal[P];
int xStart[N + 1], yStart[N + 1];
uint64_t visits[N + 1] = {};
bool search(const Axis &x, const Axis &y, int k, int budget) {
    ++visits[k];
    if (!k)
        return x.paid + y.paid <= budget;
    Edge xs[P];
    int nx = xMoves(x, k, min(cap, budget - y.floorCost), xs);
    if (!nx)
        return false;
    int minX = xs[0].tail;
    for (int i = 1; i < nx; ++i)
        minX = min(minX, xs[i].tail);
    int lower[3] = {y.bound(0, k), y.bound(1, k), y.bound(2, k)};
    int ys[P], ny = starts(y, k, lower, budget - minX, ys);
    if (!ny)
        return false;
    int yBound[P] = {};
    for (int i = 0; i < nx; ++i) {
        int a = xs[i].start, c = (a + k) % P;
        int left = budget - xs[i].tail;
        if (left < lower[0])
            continue;
        auto h = strip[k][a];
        bool oldA = x.used.has(a), oldC = x.used.has(c);
        for (int j = 0; j < ny; ++j) {
            int u = ys[j], v = (u + k) % P;
            if (!canonical(k, u))
                continue;
            bool oldU = y.used.has(u), oldV = y.used.has(v);
            int r = (!oldU) + (!oldV);
            if (left < lower[r])
                continue;
            auto w = strip[k][u];
            int extra = (oldA ? vertical[a].newly(w) : 0) + (oldC ? vertical[c].newly(w) : 0) +
                        (oldU ? horizontal[u].newly(h) : 0) + (oldV ? horizontal[v].newly(h) : 0);
            if (extra + lower[r] > left)
                continue;
            Axis ty = y;
            ty.add(u, k);
            ty.add(v, k);
            // Ty and its bound depend on j only, so reuse the result across x starts.
            if (!yBound[j]) {
                int b = ty.bound(0, k - 1);
                if (k >= cutoff && b <= cap) {
                    auto it = graph[k].find(ty.used);
                    int g =
                        it == graph[k].end() ? cap + 1 : min(cap + 1, ty.paid + it->second.tail);
                    b = max(b, g);
                }
                yBound[j] = b;
            }
            if (yBound[j] + extra > left)
                continue;
            ty.floorCost = yBound[j];
            Axis tx = x;
            tx.add(a, k);
            tx.add(c, k);
            tx.floorCost = xs[i].tail;
            xStart[k] = a;
            yStart[k] = u;
            Mask A = vertical[a], C = vertical[c], U = horizontal[u], V = horizontal[v];
            vertical[a] = A | w;
            vertical[c] = C | w;
            horizontal[u] = U | h;
            horizontal[v] = V | h;
            if (search(tx, ty, k - 1, budget - extra))
                return true;
            vertical[a] = A;
            vertical[c] = C;
            horizontal[u] = U;
            horizontal[v] = V;
        }
    }
    return false;
}

// Direct plane check. The label is (orientation, x, y) for a unit edge.
int countEdges(bool wrap) {
    set<tuple<int, int, int>> edges;
    auto coord = [&](int a) { return wrap ? a % P : a; };
    for (int k = 1; k <= N; ++k) {
        int x = xStart[k], y = yStart[k];
        for (int i = 0; i < k; ++i)
            for (int d : {0, k}) {
                edges.emplace(0, coord(x + d), coord(y + i));
                edges.emplace(1, coord(x + i), coord(y + d));
            }
    }
    return int(edges.size());
}
int main(int argc, char **argv) {
    bool control = argc == 2 && string_view(argv[1]) == "--control";
    require(argc == 1 || control);
    prepare();
    for (int k = 3; k <= N; ++k)
        xStart[k] = yStart[k] = 5 * ((47 - k) / 5);
    xStart[1] = 0;
    yStart[1] = 46;
    xStart[2] = 45;
    yStart[2] = 0;
    require(countEdges(false) == 939);
    cout << "Plane construction: 939\n";
    // Clear the example before searching, including in the positive control.
    for (int k = 1; k <= N; ++k)
        xStart[k] = yStart[k] = 0;
    Axis s;
    s.add(0, N);
    s.add(N, N);
    int val = price(s, cap - s.paid);
    require(s.paid + val <= cap);
    build(s, 46, val);
    s.floorCost = s.paid + val;
    cout << "Minimum one-axis projection: " << s.floorCost << "\n";
    cout << "Projection calls: " << projectionCalls << "\n";
    cout << "Support counts from level 47 through " << cutoff << ":";
    for (int k = N; k >= cutoff; --k)
        cout << " " << graph[k].size();
    cout << endl;
    vertical[0] = vertical[N] = horizontal[0] = horizontal[N] = strip[N][0];
    bool found = search(s, s, 46, control ? 939 : 938);
    uint64_t total = 0;
    cout << "Visits from remaining length 46 through 0:";
    for (int k = 46; k >= 0; --k) {
        cout << " " << visits[k];
        total += visits[k];
    }
    cout << "\nTotal visits: " << total << '\n';
    if (found) {
        int score = countEdges(true);
        cout << "Torus solution: " << score << "\n";
        for (int k = 1; k <= N; ++k)
            cout << k << " " << xStart[k] << " " << yStart[k] << "\n";
        require(control && score == 939);
    } else {
        require(!control);
        cout << "No torus placement at budget 938. The planar minimum is 939.\n";
    }
}
