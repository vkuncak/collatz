// CPU timing of Collatz.Prefix.sieve 400 22 from PrefixMerge.lean.
// g++ -O3 -std=c++17 -Wall -Wextra bench_prefix_merge.cpp -o bench_prefix_merge
// ./bench_prefix_merge
// The measured code includes the counters and arithmetic checks. No bitmap.
// A failed check or an out-of-range operation terminates the benchmark.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using U = std::uint64_t;

U add(U a, U b) {
    U v;
    if (__builtin_add_overflow(a, b, &v)) std::abort();
    return v;
}
U mul(U a, U b) {
    U v;
    if (__builtin_mul_overflow(a, b, &v)) std::abort();
    return v;
}
U power(U a, unsigned n) {
    U p = 1;
    for (unsigned j = 0; j < n; ++j) p = mul(p, a);
    return p;
}
U fast(U y) { return add(y/2, (y%2)*add(y, 1)); }
U slope(U y, U s) { return mul(1 + 2*(y%2), s); }

struct Counts {
    U seeds = 0, merged = 0, calls = 0, pruned = 0, leaves = 0;
    U omitted = 0, positive_tails = 0, steps = 0, longest = 0;
} c;

bool tail(U x, unsigned fuel, U y) {
    U steps = 0;
    while (y >= x) {
        if (steps == fuel) return false;
        y = fast(y);
        ++steps;
    }
    c.positive_tails += steps > 0;
    c.steps += steps;
    c.longest = std::max(c.longest, steps);
    return true;
}

bool tree(unsigned fuel, unsigned k, U x, U d, U y, U s) {
    ++c.calls;
    if (k == 0) {
        ++c.leaves;
        if (x%3 == 2 || x%9 == 4) {
            ++c.omitted;
            return true;
        }
        return tail(x, fuel, y);
    }
    if (y < x && s <= d) {
        ++c.pruned;
        return true;
    }
    if (!tree(fuel, k-1, x, mul(2,d), fast(y), slope(y,s))) return false;
    U z = add(y,s);
    return tree(fuel, k-1, add(x,d), mul(2,d), fast(z), slope(z,s));
}

bool seed(unsigned fuel, unsigned k, unsigned a, U b) {
    ++c.seeds;
    U r = mul(power(2,a), b) - 1;
    U d = power(2,a+2);
    if (mul(power(3,a), b)%4 == 1) {
        ++c.merged;
        return true;
    }
    U y = r;
    unsigned odd = 0;
    for (unsigned j = 0; j < a+2; ++j) {
        odd += y%2;
        y = y%2 ? add(mul(3,y), 1)/2 : y/2;
    }
    // Nat subtraction saturates. Also keep seeds with a+2 > k.
    return tree(fuel, k > a+2 ? k-(a+2) : 0, r, d, y, power(3,odd));
}

bool sieve(unsigned fuel, unsigned k) {
    for (unsigned a = 2; a <= k; ++a)
        if (!seed(fuel,k,a,1) || !seed(fuel,k,a,3)) return false;
    return true;
}

int main() {
    using Clock = std::chrono::steady_clock;
    // One warm-up, then 51 independent short wall-clock measurements.
    // Read the fuel afresh to prevent reuse of a constant result.
    volatile unsigned fuel = 400;
    std::array<double,51> ms;
    for (int i = -1; i < int(ms.size()); ++i) {
        c = {};
        auto start = Clock::now();
        bool ok = sieve(fuel,22);
        auto end = Clock::now();
        if (!ok || c.calls != 172529 || c.positive_tails != 42395 || c.longest != 202)
            std::abort(); // compare with barina_counts.txt
        if (i >= 0) ms[i] = std::chrono::duration<double,std::milli>(end-start).count();
    }
    std::sort(ms.begin(), ms.end());
    std::cout << "sieve 400 22 = true\nseeds " << c.seeds << " merged " << c.merged
              << " tree_calls " << c.calls << " pruned " << c.pruned
              << " leaves " << c.leaves << " omitted " << c.omitted
              << "\npositive_tails " << c.positive_tails << " tail_steps " << c.steps
              << " longest " << c.longest << "\n51 runs in ms, min " << ms.front()
              << " median " << ms[ms.size()/2] << " max " << ms.back() << '\n';
}
