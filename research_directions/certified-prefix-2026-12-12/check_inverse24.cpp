// g++ -std=c++17 -O3 -Wall -Wextra check_inverse24.cpp -o /tmp/check_inverse24
// /tmp/check_inverse24 /tmp/e24 /tmp/inverse24
// Both outputs are raw little-endian bitmaps, one bit per source residue.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using U = std::uint64_t;
constexpr int depth = 24;
constexpr U size = U(1) << depth;
using Map = std::array<unsigned char, size/8>;
static Map equal_time, general;
static U pow3[depth+1];

// Invert j steps from the endpoint, retaining b unused odd steps.
// At this node the comparison source would have stride 2^j * 3^b.
// No continuation can work if j+b > depth, since even using all b
// remaining odd inversions leaves stride at least 2^(j+b).
// All partial values fit: the endpoint is below 3^24, and each
// inversion at most doubles it, so all values are less than 6^24.
template<bool fixed>
static bool match(U x, U y, int j, int b) {
    if (y < x && (fixed ? (j == depth && b == 0) : pow3[b] <= (size >> j)))
        return true;
    if (j == depth) return false;
    if (b && y%3 == 2 && match<fixed>(x, (2*y-1)/3, j+1, b-1)) return true;
    return j+b < depth && match<fixed>(x, 2*y, j+1, b);
}

static void save(const Map &bits, const char *path) {
    auto f = std::fopen(path, "wb");
    if (!f || std::fwrite(bits.data(), 1, bits.size(), f) != bits.size()
        || std::fclose(f)) std::exit(1);
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    pow3[0] = 1;
    for (int j=1; j<=depth; ++j) pow3[j] = 3*pow3[j-1];
    unsigned live = 0, standard = 0, remaining = 0;
    for (U x=2; x<size; ++x) {
        U y=x;
        int o=0, j=0;
        while (j<depth) {
            if (y%2) { y=(3*y+1)/2; ++o; }
            else y/=2;
            ++j;
            if (pow3[o] < (U(1)<<j)) break;
        }
        if (j<depth || pow3[o]<size) continue;
        assert(y>0 && y<pow3[depth]);
        ++live;
        if (match<true>(x, y, 0, o)) continue;
        ++standard;
        equal_time[x/8] |= 1u<<(x%8);
        if (match<false>(x, y, 0, o)) continue;
        ++remaining;
        general[x/8] |= 1u<<(x%8);
    }
    std::printf("prefix %u equal_time %u general %u\n", live, standard, remaining);
    save(equal_time, argv[1]);
    save(general, argv[2]);
}
