// Supplement check_density.py with exact residue counts for 36 <= r <= 40.
// We use the signed shift w = v - 9*u*2^r. The computation does not assume
// that w is a positive input. Only its first r parity bits are used.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using Int = std::int64_t;
constexpr Int power = 14348907; // 3^15

int main() {
    for (int r = 36; r <= 40; ++r) {
        const Int scale = Int{1} << r;
        // ceil(-880*scale/power) through floor(25*scale/power), inclusive.
        // C++ signed division truncates towards zero.
        const Int lo = -(880*scale/power);
        const Int hi = 25*scale/power;
        std::array<Int, 27> counts{};
        for (Int w = lo + (lo % 2 == 0); w <= hi; w += 2) {
            if (w % 3 == 0) continue;
            Int n = w;
            int ones = 0;
            for (int i = 0; i < r; ++i) {
                if (n <= -(Int{1} << 52) || n >= (Int{1} << 52))
                    throw std::runtime_error("state outside safety range");
                if (n % 2 == 0) {
                    n /= 2;
                } else {
                    n = (3*n+1)/2;
                    ++ones;
                }
            }
            if (ones < 15) continue;
            Int factor = 1;
            for (int j = 15; j < ones; ++j) factor *= 3;
            if (8*factor <= n && n <= 25*factor)
                ++counts[(w%27+27)%27];
        }
        std::cout << r;
        for (auto c : counts) std::cout << ' ' << c;
        std::cout << '\n';
    }
}
