// Independent discovery of the targets of Collatz.DropScan.goal32.
// This small, bounded search supplies no evidence to the Lean kernel.
// Build with g++ -O3 -std=c++17 -Wall -Wextra; leave assertions enabled.
#ifdef NDEBUG
#error This program requires its overflow and budget checks
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using Wide = unsigned __int128;
using Nat = std::uint64_t;
constexpr unsigned bits = 23;
constexpr Nat stepSize = Nat{1} << bits;
constexpr Nat end = Nat{1} << 32;

std::string digits(Wide x) {
    if (x < 10) return std::to_string(unsigned(x));
    return digits(x / 10) + char('0' + x % 10);
}
Wide step(Wide y) {
    assert(y < (Wide{1} << 126));
    return (y >> 1) + (y & 1 ? y + 1 : 0);
}
struct Results {
    unsigned last = 0;
    Nat slow = 0;
    Wide high = 0;
    std::vector<std::pair<Nat, unsigned>> ties;
    void replay(Nat x) {
        unsigned t = 0;
        Wide y = x;
        do {
            assert(t < 4096);
            ++t;
            y = step(y);
            if (y > high) {
                ties.clear();
                high = y;
            }
            if (y == high) ties.emplace_back(x, t);
        } while (y >= x);
        if (t > last) {
            last = t;
            slow = x;
        }
    }
};

int main() {
    Results answer;
    Nat classes = 0;
    // Even x drops by step 1, x = 1 mod 4 above 1 by step 2.
    for (Nat r = 3; r < stepSize; r += 4) {
        Wide y = r, slope = 1;
        for (unsigned j = 0; j < bits; ++j) {
            slope *= (y & 1) ? 3 : 1;
            y = step(y);
            if (y < r) break;
        }
        // A dropping low representative has slope < 1 at the drop.
        if (y < r) continue;
        ++classes;
        for (Nat x = r; x < end; x += stepSize, y += slope) {
            Wide z = y;
            for (unsigned j = bits; z >= x; ++j) {
                assert(j < 4096);
                z = step(z);
                if (j + 1 > answer.last || z >= answer.high) {
                    // The lift might have dropped even earlier. Count only
                    // times and ties confirmed from the actual start.
                    answer.replay(x);
                    break;
                }
            }
        }
    }
    // Even the fastest possible growth in the skipped early columns
    // is too small. Also x = 2^32 is even.
    Wide early = end;
    for (unsigned j = 0; j < bits; ++j) early = (3 * early + 1) / 2;
    assert(answer.last > bits && answer.high > early);
    std::cout << "classes " << classes << ", lifts " << classes * (end / stepSize)
              << "\nlatest first drop " << answer.last << " from " << answer.slow
              << "\npeak " << digits(answer.high) << "\nstart steps odd\n";
    std::sort(answer.ties.begin(), answer.ties.end());
    for (auto [x, t] : answer.ties) {
        unsigned odd = 0;
        Wide z = x;
        for (unsigned j = 0; j < t; ++j) {
            odd += z & 1;
            z = step(z);
        }
        assert(z == answer.high);
        std::cout << x << ' ' << t << ' ' << odd << '\n';
    }
}
