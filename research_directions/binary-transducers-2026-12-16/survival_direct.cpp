// Independent state count with the original carries c, without modular
// inversion, cyclic shifts or simultaneous updates of paired positions.
// g++ -O3 -std=c++20 survival_direct.cpp -o /tmp/direct && /tmp/direct 64
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Bank = std::vector<U>;
using Layer = std::vector<Bank>;

int main(int argc, char **argv) {
    int k = argc > 1 ? std::stoi(argv[1]) : 0;
    if (k < 1 || k > 64)
        throw std::invalid_argument("use 1 <= k <= 64");
    U top = 1;
    int H = 0;
    while (top <= (~U(0) >> (64-k))/3) {
        top *= 3;
        ++H;
    }
    int s = std::bit_width(top);
    int cut = std::min(s, s-s/2+3);
    Layer src(H+1);
    src[0] = {0};
    U total = 1, peak = 0;
    int first = 0;
    for (int d = 0; d <= k; ++d) {
        U n = d > H;
        for (auto &v : src) {
            if (d < cut) n += v.size();
            else for (U x : v) n += std::popcount(x);
        }
        std::cout << d << ' ' << n << std::endl;
        if (n > peak) peak = n, first = d;
        total += n;
        if (d >= s) continue;
        Layer dst(H+1);
        U M = U(1) << (s-1-d);
        U q = 1;
        for (int h = 0; h <= H; ++h, q *= 3) {
            if (src[h].empty()) continue;
            auto store = [&](int j, U v) {
                if (d+1 < cut) dst[j].push_back(v);
                else {
                    if (dst[j].empty()) dst[j].resize((M+63)/64);
                    dst[j][v/64] |= U(1) << (v%64);
                }
            };
            bool keep = d < 63 && q >= (U(1) << (d+1));
            auto step = [&](U c) {
                // Unsigned wrap preserves every low bit required here.
                // The 64-bit case at d=0 has only c=0 and q=1.
                U x = c, y = c+q;
                if (x & 1) std::swap(x,y);
                if (keep) store(h, (x/2) & (M-1));
                if (h < H) store(h+1, (3*(y/2)+2) & (M-1));
            };
            if (d < cut) {
                for (U c : src[h]) step(c);
            } else {
                for (U i = 0; i < src[h].size(); ++i)
                    for (U x = src[h][i]; x; x &= x-1)
                        step(i*64+std::countr_zero(x));
            }
            Bank().swap(src[h]);
        }
        if (d+1 < cut) {
            for (auto &v : dst) {
                std::sort(v.begin(), v.end());
                v.erase(std::unique(v.begin(), v.end()), v.end());
            }
        }
        src = std::move(dst);
    }
    std::cout << k << ' ' << s << ' ' << total << ' ' << peak << ' '
              << first << ' ' << std::bit_width(peak) << std::endl;
}
