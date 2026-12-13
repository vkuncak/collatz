// Stream integer upper bounds on squared row amplitudes to phases.py.
// Build with c++ -std=c++17 -O3. The only input is written by phases.py.
// All error bounds, including the wrap at 2^64, are proved in PHASES.md.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using std::int32_t;
using std::int64_t;
using std::uint32_t;
using std::uint64_t;

struct Point { int32_t x, y; };
static Point unit[65536];

static void circle() {
    constexpr int64_t scale = 1LL << 30;
    int64_t x = scale, y = 0;
    for (auto &p : unit) {
        p = {int32_t(x / 32768), int32_t(y / 32768)};
        const int64_t dx = (-5*x - 102944*y) / scale;
        const int64_t dy = (102944*x - 5*y) / scale;
        x += dx;
        y += dy;
    }
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    const int n = std::atoi(argv[1]);
    if (n < 1 || n > 7) return 2;
    using Row = std::array<uint64_t,512>;
    Row rows[7];
    for (int j=0; j<n; ++j)
        if (std::fread(rows[j].data(), sizeof(uint64_t), 512, stdin) != 512) return 3;
    circle();
    const uint32_t K = 1u << (3*n+2);
    for (uint32_t h=1; h<K; ++h) {
        uint64_t out[7];
        for (int j=0; j<n; ++j) {
            int64_t sx=0, sy=0;
            for (uint64_t t : rows[j]) {
                const auto &p = unit[(h*t) >> 48];
                sx += p.x;
                sy += p.y;
            }
            const auto x = std::abs(sx) + 16*512;
            const auto y = std::abs(sy) + 16*512;
            out[j] = uint64_t(x*x + y*y);
        }
        if (std::fwrite(out, sizeof(uint64_t), n, stdout) != unsigned(n)) return 4;
    }
    return std::fflush(stdout) != 0;
}
