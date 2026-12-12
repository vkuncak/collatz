// Enumerate the possible anchor values after 36 additional odd inversions.
// Compile as C++17. Weight and tail arithmetic are done separately in Python.
#include <array>
#include <cstdint>
#include <iostream>

using U = std::uint64_t;
constexpr unsigned depth = 36;
constexpr unsigned maximum = 75;
constexpr U limit = 56632668;  // checked with exact powers in check.py

// An inverse path on negative integers starts at -1. Reversing its
// absolute values is deterministic. Each remaining doubling contributes
// at most one factor 2, so a value above the bound is impossible.
bool center(U c, unsigned remaining) {
    while (c > 1 && c <= (U{1} << remaining)) {
        if (c % 2) {
            c = (3*c-1)/2;
        } else {
            c /= 2;
            --remaining;   // c >= 2 implies remaining >= 1
        }
    }
    return c == 1 && remaining == 0;
}

int main() {
    std::array<std::array<U, 27>, maximum+1> count{};
    for (U v = 1; v <= limit; v += 2) {
        if (v%3 == 0) continue;
        U n = v;
        unsigned l = 0, j = 0;
        while (j < depth && l < maximum) {
            if (n % 2) {
                n = (3*n+1)/2;
                ++j;
            } else {
                n /= 2;
            }
            ++l;
        }
        if (j < depth) continue;
        // The intervals [224*2^r,225*2^r) are disjoint.
        for (unsigned r = 0; r+l <= maximum; ++r) {
            if (n < (U{224} << r)) break;
            if (n >= (U{225} << r)) continue;
            if (center((U{225} << r)-n, r))
                ++count[l+r][v%27];
            break;
        }
    }
    for (unsigned e = depth; e <= maximum; ++e) {
        std::cout << e;
        for (auto n : count[e]) std::cout << " " << n;
        std::cout << "\n";
    }
}
