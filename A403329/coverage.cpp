// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Hudi He
// Finite certificate for the cofinite stable spectrum of A403329.
// C++20, no external libraries. No floating point and no optional assertions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

using namespace std;
using Wide = int64_t;
using Word = uint64_t;
using Bits = vector<Word>;
using Interval = pair<int, int>;
using Family = vector<Interval>;
using Layer = vector<Family>;

constexpr int first = 14265645;
constexpr int grid = 100000;
constexpr int scale = 100000000;
constexpr int normal_state = 0xff00;
constexpr int mask_count = 1 << 16;
constexpr int seed_length = 13;

void require(bool ok, const char* reason) {
    if (!ok) throw runtime_error(reason);
}

array<int, 14> weights() {
    array<Wide, 14> m{1, 2, 7};
    array<int, 14> w{};
    for (int j = 3; j <= 13; ++j) m[j] = 4 * m[j-1] - 2 * m[j-2];
    for (int j = 0; j <= 13; ++j) {
        for (int i = 0; i <= j; ++i) w[j] += int(m[i] * m[j-i]);
    }
    return w;
}
const auto w = weights();

// Bits are numbered starting at zero, little end first within each word.
void include_shift(Bits& dst, const Bits& src, int shift) {
    size_t start = shift / 64;
    int bits = shift % 64;
    require(start + src.size() <= dst.size(), "shift outside maximum");
    Word* out = dst.data() + start;
    if (bits == 0) {
        for (size_t j = 0; j < src.size(); ++j) out[j] |= src[j];
        return;
    }
    Word carry = 0;
    for (size_t j = 0; j < src.size(); ++j) {
        out[j] |= (src[j] << bits) | carry;
        carry = src[j] >> (64 - bits);
    }
    if (carry != 0) {
        require(start + src.size() < dst.size(), "carry outside maximum");
        out[src.size()] |= carry;
    }
}

// Compute all losses relative to the sorted assignment on this alphabet.
// Subset masks here index 13 labels, not the 16 offsets of the automaton.
Bits losses(const array<int, seed_length>& alphabet) {
    constexpr int count = 1 << seed_length;
    vector<Bits> dp(count);
    dp[0] = {1};
    for (int k = 1; k <= seed_length; ++k) {
        for (unsigned subset = 1; subset < count; ++subset) {
            if (popcount(subset) != k) continue;
            array<int, seed_length> v{};
            int t = 0;
            for (unsigned q = subset; q; q &= q-1) v[t++] = alphabet[countr_zero(q)];
            int maximum = 0;
            for (int i = 0; i < k; ++i) maximum += (v[k-1-i] - v[i]) * w[k-1-i];
            Bits& result = dp[subset];
            result.assign(1 + maximum / 64, 0);
            int shift = 0;
            int j = 0;
            for (unsigned q = subset; q; q &= q-1, ++j) {
                if (j > 0) shift += (v[j] - v[j-1]) * (w[k-1] - w[k-1-j]);
                unsigned rest = subset ^ (q & -q);
                include_shift(result, dp[rest], shift);
            }
            require((result.front() & 1) && (result.back() >> (maximum % 64)) == 1,
                    "incorrect minimum or maximum");
        }
        for (unsigned subset = 0; subset < count; ++subset) {
            if (popcount(subset) == k-1) Bits().swap(dp[subset]);
        }
    }
    return std::move(dp.back());
}

// Count the ones of [0, end), including a possible partial word at the end.
int count_below(const Bits& b, int end) {
    require(end >= 0 && size_t(end) <= 64 * b.size(), "bad bit index");
    int count = 0;
    for (int i = 0; i < end / 64; ++i) count += popcount(b[i]);
    if (end % 64) count += popcount(b[end/64] & ((Word(1) << (end%64)) - 1));
    return count;
}

void check_run(const Bits& b, int left, int right) {
    require(count_below(b, right+1) - count_below(b, left) == right-left+1,
            "missing integer in seed interval");
}

void check_identity(const Bits& b) {
    int end = w[13] - w[12];
    int present = count_below(b, end);
    int maximum = int(64 * b.size()) - countl_zero(b.back()) - 1;
    require(maximum == 201188352 && end == 34546160 && present == 34085884,
            "incorrect base spectrum");
    int last = 186922707;
    check_run(b, first, last);
    for (int gap : {first-1, last+1}) {
        require(((b[gap/64] >> (gap%64)) & 1) == 0, "expected missing endpoint");
    }
    cout << "D13 max " << maximum << ", present below " << end << " = " << present
         << ", absent = " << end-present << ", closed run [" << first << ", "
         << last << "], both neighbours missing" << endl;
}

// The 35 seed alphabets are a triple from [-4,2] followed by 3,...,12.
Layer seed_layer() {
    Layer layer(mask_count);
    int seeds = 0;
    for (unsigned triple = 0; triple < 128; ++triple) {
        if (popcount(triple) != 3) continue;
        unsigned state = (triple << 4) | 0xf800u;
        array<int, seed_length> labels{};
        iota(labels.begin(), labels.end(), 0);
        int pos = 0;
        for (unsigned q = triple; q; q &= q-1) labels[pos++] = countr_zero(q) - 4;
        int offset = 0;
        for (int i = 0; i < seed_length; ++i) offset += (labels[i]-i) * w[12-i];

        Bits b = losses(labels);
        if (state == normal_state) {
            check_identity(b);
            require(first + 13*w[12] <= 186922707, "identity interval too long");
            layer[state] = {{0, 13*grid}};
        } else {
            check_run(b, 54000000-offset, 177000000-offset);
            layer[state] = {{31*grid/10, 25*grid/2}};
        }
        ++seeds;
    }
    require(seeds == 35 && first*10LL + 31LL*w[12] >= 540000000 &&
            first*2LL + 25LL*w[12] <= 354000000, "seed normalisation");
    cout << "13: verified " << seeds << " seed alphabets" << endl;
    return layer;
}

// Ratios are enclosed in intervals of integers divided by 10^8.
// All denominators are positive. C++ integer division truncates toward zero.
int floor_div(Wide x, int y) {
    return int(x / y - (x % y < 0));
}

int ceil_div(Wide x, int y) {
    return -floor_div(-x, y);
}

Interval recurrence(Interval v) {
    constexpr Wide twice = Wide(2) * scale * scale;
    return {4*scale - ceil_div(twice, v.first), 4*scale - floor_div(twice, v.second)};
}

array<Interval, 5001> ratio_bounds() {
    array<Interval, 5001> r{};
    Interval a{350000000, 350000000};  // m_2/m_1
    Interval b{87500000, 87500000};    // m_2/(2 W_1)
    r[2] = {450000000, 450000000};     // W_2/W_1
    for (int j = 3; j <= 5000; ++j) {
        a = recurrence(a);
        Interval prev = r[j-1];
        b = {floor_div(Wide(b.first) * a.first, prev.second),
             ceil_div(Wide(b.second) * a.second, prev.first)};
        Interval base = recurrence(prev);
        r[j] = {base.first + b.first, base.second + b.second};
        require(r[j].first >= 341400000 && r[j].second <= 450000000, "ratio bounds");
    }
    require(r[95].second <= 345000000, "tail ratio upper bound");
    require(r[5000].second <= 341500000, "multiplicity ratio upper bound");
    cout << "10^8 R_95 in [" << r[95].first << ", " << r[95].second << "]" << endl;
    cout << "10^8 R_5000 in [" << r[5000].first << ", " << r[5000].second << "]" << endl;
    return r;
}

int width(Interval x) {
    return x.second - x.first;
}

// Only overlap or actual contact on the real line permits merging.
void trim(Family& v, size_t cap) {
    sort(v.begin(), v.end());
    size_t used = 0;
    for (Interval x : v) {
        if (width(x) <= 0) continue;
        if (used && x.first <= v[used-1].second) {
            v[used-1].second = max(x.second, v[used-1].second);
        } else {
            v[used++] = x;
        }
    }
    v.resize(used);
    if (used <= cap) return;
    auto prefer = [](Interval a, Interval b) {
        if (width(a) != width(b)) return width(a) > width(b);
        return a.first < b.first;
    };
    nth_element(v.begin(), v.begin()+cap, v.end(), prefer);
    v.resize(cap);
    sort(v.begin(), v.end());
}

struct Edge {
    int digit;
    unsigned child;
};

struct State {
    unsigned mask;
    vector<Edge> choices;
};

vector<State> graph() {
    vector<State> states;
    for (unsigned s = 0; s < mask_count; ++s) {
        if (popcount(s) != 8) continue;
        State state{s, {}};
        unsigned pool = s | (1u << 16);
        unsigned allowed = (s & 1) ? 1 : pool;
        for (unsigned q = allowed; q; q &= q-1) {
            unsigned child = (pool ^ (q & -q)) >> 1;
            require(popcount(child) == 8 && child < mask_count, "bad edge");
            state.choices.push_back({countr_zero(q)-8, child});
        }
        states.push_back(std::move(state));
    }
    require(states.size() == 12870, "state count");
    return states;
}

// For every R in the supplied band, [lo,hi] is inside
// digit*grid + [x,y]/R. The sign decides which end is worst.
void images(const State& s, const Layer& prev, Interval ratio, Family& parts) {
    parts.clear();
    for (auto [digit, child] : s.choices) {
        for (auto [x, y] : prev[child]) {
            int lo = ceil_div(Wide(x)*scale, x >= 0 ? ratio.first : ratio.second);
            int hi = floor_div(Wide(y)*scale, y >= 0 ? ratio.second : ratio.first);
            if (lo < hi) parts.emplace_back(digit*grid + lo, digit*grid + hi);
        }
    }
}

void advance(const vector<State>& states, const Layer& prev, Layer& next,
             Interval ratio, size_t cap) {
    Family parts;
    for (const State& s : states) {
        images(s, prev, ratio, parts);
        trim(parts, cap);
        next[s.mask] = parts;
    }
}

// Within each block of four, mark intervals admitting one or two paths.
// For a given digit the input intervals are disjoint, hence an overlap
// between two images always supplies two different first digits.
void check_doubling(const vector<State>& states, const Layer& stable) {
    constexpr Interval band{341400000, 341500000};
    Layer single = stable, multiple(mask_count);
    Layer next_single(mask_count), next_multiple(mask_count);
    Family one, two;
    Layer at60;
    for (int block = 1; block <= 66; ++block) {
        for (int step = 1; step <= 4; ++step) {
            for (const State& s : states) {
                images(s, single, band, one);
                images(s, multiple, band, two);
                sort(one.begin(), one.end());
                int furthest = -20*grid;
                for (auto [x,y] : one) {
                    if (x < furthest) two.emplace_back(x, min(y, furthest));
                    furthest = max(furthest, y);
                }
                trim(one, 20);
                trim(two, 20);
                next_single[s.mask] = one;
                next_multiple[s.mask] = two;
            }
            single.swap(next_single);
            multiple.swap(next_multiple);
        }
        single.swap(multiple);
        for (auto& f : multiple) f.clear();
        const auto& cells = single[normal_state];
        auto covering = find_if(cells.begin(), cells.end(), [](Interval z) {
            return z.first <= grid/2 && z.second >= 3*grid;
        });
        require(covering != cells.end(), "short doubling interval");
        if (block == 60) at60 = single;
        if (block >= 60) {
            size_t live = 0, count = 0;
            for (const auto& f : single) {
                live += !f.empty();
                count += f.size();
            }
            cout << "Doubling: block " << block << ", states " << live
                 << ", intervals " << count << ", identity [" << covering->first
                 << ", " << covering->second << "]/" << grid << endl;
        }
    }
    require(single == at60, "doubling cycle failed to close");
}

// Independently check the fixed-point inclusion, without trimming or rounding
// the preimages. Compare rational endpoints by cross multiplication.
struct Fraction {
    Wide num;
    int den;
    bool operator<(const Fraction& other) const {
        // Divide out the common 10^5 in 341400000 and 345000000 first.
        return num * other.den < other.num * den;
    }
};

void verify_closure(const vector<State>& states, const Layer& f) {
    using Segment = pair<Fraction, Fraction>;
    vector<Segment> images;
    for (const State& s : states) {
        if (f[s.mask].empty()) continue;
        images.clear();
        // Enumerate digits directly, including the incoming offset 8.
        for (int d = -8; d <= 8; ++d) {
            unsigned available = s.mask | (1u << 16);
            unsigned chosen = 1u << (d+8);
            if (!(available & chosen) || ((available-chosen) & 1)) continue;
            unsigned child = (available-chosen)/2;
            auto endpoint = [d](int value, int denominator) -> Fraction {
                return {Wide(d)*grid*denominator + Wide(value)*1000, denominator};
            };
            for (auto [x, y] : f[child]) {
                Fraction left = endpoint(x, x >= 0 ? 3414 : 3450);
                Fraction right = endpoint(y, y >= 0 ? 3450 : 3414);
                if (left < right) images.emplace_back(left, right);
            }
        }
        sort(images.begin(), images.end(), [](const Segment& a, const Segment& b) {
            return a.first < b.first;
        });
        for (auto [x, y] : f[s.mask]) {
            Fraction reached{x, 1};
            for (auto [left, right] : images) {
                if (reached < left) break;
                if (reached < right) reached = right;
            }
            require(!(reached < Fraction{y, 1}), "uncovered invariant interval");
        }
    }
}

void report(int k, const Layer& f) {
    size_t live = 0, total = 0;
    for (const auto& v : f) {
        live += !v.empty();
        total += v.size();
    }
    cout << k << ": states " << live << ", intervals " << total << ", identity";
    for (auto [a,b] : f[normal_state]) {
        if (a <= 0 && b >= 0) cout << " [" << a << ", " << b << "]/" << grid;
    }
    cout << endl;
}

int main() {
    auto ratios = ratio_bounds();
    auto states = graph();
    Layer current = seed_layer();
    Layer next(mask_count);
    for (int k = 14; k <= 240; ++k) {
        Interval ratio = k < 96 ? ratios[k-1] : Interval{341400000, 345000000};
        advance(states, current, next, ratio, k < 38 ? 112 : 16);
        bool closed = k >= 96 && current == next;
        current.swap(next);
        const auto& normal = current[normal_state];
        require(!normal.empty() && normal[0].first <= 0 && normal[0].second >= 5*grid,
                "short intermediate interval");
        if (k <= 16 || k == 38 || k == 95 || k == 96 || closed) report(k, current);
        if (closed) {
            verify_closure(states, current);
            require(normal[0].second >= 10*grid, "short identity interval");
            cout << "PASS: [0,5] throughout, exact closure with [0,10]" << endl;
            check_doubling(states, current);
            cout << "PASS: four-step certificate for the multiplicity lower bound" << endl;
            return 0;
        }
    }
    throw runtime_error("no certificate found");
}
