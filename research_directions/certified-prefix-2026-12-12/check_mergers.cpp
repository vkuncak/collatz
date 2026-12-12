// Reproduce MERGERS.txt with GCC or Clang on a machine with 128-bit integers.
// g++ -std=c++17 -O3 -Wall -Wextra check_mergers.cpp -o check_mergers
// ./check_mergers > MERGERS.txt
//
// T(x) = x/2 for even x and (3x+1)/2 for odd x.  Scan 0 <= r < 2^k.
// A live residue satisfies 3^o > 2^j at every positive prefix j, with
// o the number of odd inputs in that prefix.  All reported filters start
// with the live residues.  The mod9 column additionally excludes r = 2
// mod 3 or 4 mod 9 in this first block.  No earlier witness needs to pass
// that extra filter.  The tail cost counts individual T steps beyond k
// until the first value strictly below r, summed over the indicated set.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "Run this check with assertions enabled."
#endif

using u64 = std::uint64_t;
using u32 = std::uint32_t;
using u128 = __uint128_t;

static u64 three[35];

static void check_scores() {
    three[0] = 1;
    for (int j = 1; j <= 34; ++j) {
        three[j] = 3 * three[j-1];
        for (int o = 0; o <= j; ++o)
            assert((317*o >= 200*j) == (three[o] > (u64(1) << j)));
    }
    assert(three[34] < (u64(1) << 58));
    assert(3 * three[17] < (u64(1) << 32));
}

// T^b(x + 2^b q) = z + m q with m = 3^o.  The low b bits fix
// the entire b-step parity word.  Include the empty prefix in low.
struct Half {
    u32 z, m;
    int o, low;
};

static std::vector<Half> halves(int b) {
    std::vector<Half> table(1u << b);
    for (u32 x = 0; x < table.size(); ++x) {
        auto &a = table[x];
        a = {x, 1, 0, 0};
        for (int j = 1; j <= b; ++j) {
            if (a.z & 1) {
                a.z = (3*a.z + 1) / 2;
                a.m *= 3;
                ++a.o;
            } else {
                a.z /= 2;
            }
            a.low = std::min(a.low, 317*a.o - 200*j);
        }
        assert(a.z < three[b] && a.m == three[a.o]);
    }
    return table;
}

struct Totals {
    u64 count = 0, mod9 = 0, tail = 0, tail_mod9 = 0;
    void add(bool pass, u64 steps) {
        ++count;
        tail += steps;
        if (pass) {
            ++mod9;
            tail_mod9 += steps;
        }
    }
    void print(const char *name) const {
        std::cout << name << ' ' << count << ' ' << mod9 << ' '
                  << tail << ' ' << tail_mod9 << '\n';
    }
};

struct Slot {
    u64 key;
    u32 generation;
    std::uint16_t position;
    bool live_seen;
};

// Independent count by parity words.  Each word of length k occurs once
// modulo 2^k.  Extending by one input bit toggles the next parity because
// the multiplier of the current word is odd.
static void check_counts(int k, u64 prefix, u64 hercher) {
    u64 ways[35][35] = {};
    for (int j = k; j >= 0; --j)
        for (int o = 0; o <= j; ++o)
            if (j == 0 || three[o] > (u64(1) << j))
                ways[j][o] = j == k ? 1 : ways[j+1][o] + ways[j+1][o+1];
    assert(prefix == ways[0][0]);
    u64 removed = 0;
    for (int a = 1; a+2 <= k; ++a)
        removed += ways[a+2][a]; // 1^a 00 survives its prefixes iff it survives the last.
    assert(hercher + removed == prefix);
}

static void run(int k) {
    assert(16 <= k && k <= 34 && k % 2 == 0);
    const int b = k/2, cutoff = (200*k + 316)/317;
    const u64 mask = (u64(1) << b) - 1, n = u64(1) << k;
    const auto table = halves(b);

    // Write 2^k T^k(r) = 3^o r + C. For odd positions i_0 < ... < i_{o-1},
    // C = sum 3^{o-1-j} 2^{i_j} <= 2^{k-o}(3^o - 2^o), since i_j <= k-o+j.
    // Matching (o, T^k(r)) at s < r therefore implies r-s < 2^{k-o}.
    // Every live r has o >= cutoff.  Scan a look-back region before each
    // chunk, retaining every eligible witness there.  Count only the chunk.
    const u64 gap = u64(1) << (k-cutoff);
    constexpr u64 span = 1u << 15, capacity = 1u << 16;
    assert(gap + span < capacity && n/span < (u64(1) << 32));
    std::vector<Slot> slots(capacity);
    std::vector<u64> gaps(gap), gaps_mod9(gap);
    Totals prefix, hercher, adjacent, same_live, full;
    u64 last_only = 0, max_steps = 0;

    u32 gen = 0;
    for (u64 start = 0; start < n; start += span) {
        ++gen;
        const u64 base = start ? start-gap : 0;
        for (u64 r = base; r < start+span; ++r) {
            const auto &lo = table[r & mask];
            const u64 y = lo.z + u64(lo.m)*(r >> b);
            const auto &hi = table[y & mask];
            const int o = lo.o + hi.o;
            if (o < cutoff) continue;
            const u64 z = hi.z + u64(hi.m)*(y >> b);
            assert(z < three[k]);

            // Full injective key.  Hashing merely chooses the first slot.
            // Linear probing always tests exact equality and never evicts
            // a current-generation key.  At most span + gap slots are used.
            const u64 key = 64*z + o;
            u64 index = (key * 0x9e3779b97f4a7c15ULL) >> 48;
            while (slots[index].generation == gen && slots[index].key != key)
                index = (index+1) & (capacity-1);
            auto &prev = slots[index];
            const bool first = prev.generation != gen;
            const u64 distance = first ? 0 : r-base-prev.position;
            assert(distance < gap && (distance == 0) == first);
            if (first) prev = {key, gen, 0, false};
            prev.position = static_cast<std::uint16_t>(r-base);

            if (r >= start) ++last_only;
            if (lo.low < 0 || 317*lo.o - 200*b + hi.low < 0) continue;
            const bool first_live = !prev.live_seen;
            prev.live_seen = true;
            if (r < start) continue;

            assert(r % 4 == 3 && z >= r);
            const bool pass = r%3 != 2 && r%9 != 4;
            ++gaps[distance];
            gaps_mod9[distance] += pass;

            // The first a = v2(r+1) steps are odd.  The next two
            // are even iff T^a(r) = 3^a ((r+1) >> a) - 1 is 0 mod 4.
            const int a = __builtin_ctzll(r+1);
            const bool initial = a+2 <= k && (three[a]*((r+1) >> a)) % 4 == 1;
            assert(!initial || distance == 1);

            u128 v = z;
            u64 steps = 0;
            while (v >= r) {
                assert(v < (u128(1) << 120) && steps < 2000);
                v = (v & 1) ? (3*v + 1) / 2 : v / 2;
                ++steps;
            }
            max_steps = std::max(max_steps, steps);
            prefix.add(pass, steps);
            if (!initial) hercher.add(pass, steps);
            if (distance != 1) adjacent.add(pass, steps);
            if (first_live) same_live.add(pass, steps);
            if (first) full.add(pass, steps);
        }
    }
    check_counts(k, prefix.count, hercher.count);
    assert(full.count == gaps[0] && full.mod9 == gaps_mod9[0]);
    assert(adjacent.count + gaps[1] == prefix.count);
    std::cout << "k=" << k << " final_guard_only=" << last_only
              << " gap_bound_exclusive=" << gap << " max_tail=" << max_steps << '\n';
    std::cout << "filter count count_mod9 tail_steps tail_steps_mod9\n";
    prefix.print("prefix");
    hercher.print("prefix+initial_ones_00");
    adjacent.print("prefix+adjacent");
    same_live.print("prefix+earlier_live");
    full.print("prefix+any_earlier");
    std::cout << "nearest_gap count count_mod9 (0 means no earlier match)\n";
    for (u64 i = 0; i < gap; ++i)
        if (gaps[i]) std::cout << i << ' ' << gaps[i] << ' ' << gaps_mod9[i] << '\n';
    if (k != 34) std::cout << '\n';
    std::cout << std::flush;
}

int main() {
    check_scores();
    for (int k : {16, 20, 24, 28, 32, 34}) run(k);
}
