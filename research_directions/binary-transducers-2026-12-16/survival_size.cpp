// Exact state counts for the first-drop test, low binary digit first.
// g++ -O3 -std=c++20 survival_size.cpp -o /tmp/size && /tmp/size 64
// Each bank holds a = carry / 3^h modulo 2^r for one rise count h.
// In sparse banks keep a sorted list. In dense banks use a bit per a.
// No state of an accepted computation is identified by a hash.

#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Big = __uint128_t;
using Bank = std::vector<U>;
using Layer = std::vector<Bank>;

// Inversion modulo 2^64. Each Newton step at least doubles precision.
// Unsigned wrap is intentional in this helper.
U inverse(U odd) {
    U t = 1;
    for (int i = 0; i < 6; ++i)
        t *= 2 - odd*t;
    assert(t*odd == 1);
    return t;
}

U half(U a, U add, bool rise, U mask) {
    return ((a >> 1) + (rise ? add : (a & 1))) & mask;
}

// Halving with either rounding is monotone, followed by a cyclic shift.
Bank image(const Bank &src, U add, bool rise, U mask) {
    Bank out;
    out.reserve(src.size());
    std::size_t split = 0;
    for (U a : src) {
        U b = half(a, add, rise, mask);
        if (!out.empty()) {
            if (out.back() == b) continue;
            if (out.back() > b) split = out.size();
        }
        out.push_back(b);
    }
    std::rotate(out.begin(), out.begin()+split, out.end());
    // Rounding up can send both endpoints to zero.
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

// Pack bits at the 32 even positions into the low half.
U compact(U x) {
    x &= 0x5555555555555555ULL;
    x = (x | (x >> 1)) & 0x3333333333333333ULL;
    x = (x | (x >> 2)) & 0x0f0f0f0f0f0f0f0fULL;
    x = (x | (x >> 4)) & 0x00ff00ff00ff00ffULL;
    x = (x | (x >> 8)) & 0x0000ffff0000ffffULL;
    return (x | (x >> 16)) & 0xffffffffULL;
}

void mark(Bank &out, U b) {
    out[b/64] |= U(1) << (b%64);
}

// OR an image into out. For ceil(a/2) each output j has parents
// 2j-1 and 2j. For floor(a/2) they are 2j and 2j+1.
void fold(Bank &out, const Bank &src, U add, bool rise, U mask) {
    if (src.empty()) return;
    if (mask < 63) {
        for (U x = src[0]; x; x &= x-1)
            mark(out, half(std::countr_zero(x), add, rise, mask));
        return;
    }
    U prev = src.back();
    U at = rise ? add : 0;
    for (U x : src) {
        U y = compact(x | (rise ? x >> 1 : (x << 1) | (prev >> 63)));
        unsigned shift = at%64;
        out[at/64] |= y << shift;
        if (shift > 32)
            out[((at+64)&mask)/64] |= y >> (64-shift);
        at = (at+32) & mask;
        prev = x;
    }
}

void measure(int k, int cutoff, bool verbose) {
    if (k < 1 || k > 64 || cutoff < 0 || cutoff > 30)
        throw std::invalid_argument("use 1 <= k <= 64, 0 <= cutoff <= 30");
    std::vector<U> powers{1};
    while (3*Big(powers.back()) < (Big(1) << k))
        powers.push_back(3*powers.back());
    int H = int(powers.size())-1;
    int s = int(std::bit_width(powers.back()));
    int to_dense = std::min(cutoff, std::max(0, s/2-2));
    Layer cur(H+1);
    cur[0] = {0};
    U total = 1, peak = 0;  // include one rejecting sink
    int first = 0;
    bool dense = false;
    for (int d = 0; d <= k; ++d) {
        U n = d > H;        // all rises have already forced a yes
        for (const auto &bank : cur) {
            if (dense) {
                for (U x : bank) n += std::popcount(x);
            } else n += bank.size();
        }
        total += n;
        if (n > peak) {
            peak = n;
            first = d;
        }
        if (verbose) std::cout << d << ' ' << n << std::endl;
        if (d >= s) continue;
        U size = U(1) << (s-d-1), mask = size-1;
        Layer next(H+1);
        bool convert = !dense && s-d-1 <= to_dense;
        for (int h = std::min(d+1, H); h >= 1; --h) {
            if (powers[h] < (Big(1) << (d+1))) break;
            // D_h = (1 + inverse(3^h mod 2^(s-d)))/2 mod size.
            U add = ((inverse(powers[h]) >> 1)+1) & mask;
            auto &out = next[h];
            if (dense || convert) {
                out.resize((size+63)/64);
                if (convert) {
                    for (U x : cur[h]) mark(out, half(x, add, false, mask));
                    for (U x : cur[h-1]) mark(out, half(x, add, true, mask));
                } else {
                    fold(out, cur[h], add, false, mask);
                    fold(out, cur[h-1], add, true, mask);
                }
            } else {
                auto a = image(cur[h], add, false, mask);
                auto b = image(cur[h-1], add, true, mask);
                out.reserve(a.size()+b.size());
                std::set_union(a.begin(), a.end(), b.begin(), b.end(),
                               std::back_inserter(out));
            }
            Bank().swap(cur[h]); // no subsequent lower h uses this bank
        }
        dense |= convert;
        cur = std::move(next);
    }
    std::cout << k << ' ' << s << ' ' << total << ' ' << peak << ' '
              << first << ' ' << std::bit_width(peak) << std::endl;
}

int main(int argc, char **argv) {
    if (argc < 2 || argc > 4) {
        std::cerr << "usage: survival_size k [dense_cutoff [verbose]]\n";
        return 1;
    }
    measure(std::stoi(argv[1]), argc > 2 ? std::stoi(argv[2]) : 30, argc > 3);
}
