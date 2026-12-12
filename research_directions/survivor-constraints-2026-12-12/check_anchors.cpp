// Finite anchor calculation for EARLY.md. No reliance on assert or wraparound.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using Nat = std::uint64_t;
constexpr Nat limit = Nat{1} << 52;
constexpr Nat first = 20 + 129140163, last = 20 + 2 * 129140163;

void require(bool ok) {
    if (!ok) throw std::runtime_error("anchor check failed");
}

struct Audit {
    Nat x, hits = 0;
    explicit Audit(Nat anchor) : x(anchor) {}
    void visit(Nat y, Nat t, Nat n) {
        if (y > x || n < x - 12) return;
        // All factors used here are below 3*limit/(x-12).
        for (Nat a = 1; a*(x-12) <= n; a *= 3) {
            if (n < a*(x+5)) {
                require(y == x && n == x && t == 0 && a == 1);
                ++hits;
            }
        }
    }
};

int main() {
    std::array<Audit, 2> windows = {Audit(first), Audit(last)};
    Nat steps = 0, peak = 0, longest = 0, sources = 0;
    for (Nat y = 20; y <= last; y += 27) {
        Nat n = y, t = 0;
        while (n != 1) {
            require(n > 0 && n < limit && t < 500);
            peak = std::max(peak, n);
            if (n >= first - 12)
                for (auto& audit : windows) audit.visit(y, t, n);
            n = (n % 2 == 0) ? n/2 : (3*n+1)/2;
            ++t;
        }
        // The subsequent 1,2 cycle misses both windows.
        ++sources;
        steps += t;
        longest = std::max(longest, t);
        if (y == first || y == last) {
            auto& audit = windows[y == first ? 0 : 1];
            require(audit.hits == 1);
            std::cout << y << " sources=" << sources << " steps=" << steps
                      << " max_time=" << longest << " peak=" << peak
                      << " hits=" << audit.hits << '\n';
        }
    }
    require(sources == 9565939 && steps == 1208097167 && longest == 481);
}
