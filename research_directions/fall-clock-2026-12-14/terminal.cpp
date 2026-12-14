// Compare terminal counts over entire bit-length bands. See README.md.
// Usage: c++ -O3 -std=c++17 terminal.cpp -o terminal && ./terminal 28
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Counts {
    std::uint16_t time;
    std::uint16_t falls;
};

struct Best {
    int score = -65536;
    unsigned start = 0;
    void offer(int value, unsigned x) {
        if (value > score) {
            score = value;
            start = x;
        }
    }
};

// Walk until the first smaller input. The suffix is already in the table.
static Counts row(unsigned x, const std::vector<Counts>& memo) {
    std::uint64_t y = x;
    unsigned t = 0, e = 0;
    do {
        if (++t > UINT16_MAX) throw std::runtime_error("time allowance exceeded");
        if (y % 2 == 0) {
            y /= 2;
            ++e;
        } else {
            if (y > (UINT64_MAX - 1) / 3) throw std::overflow_error("3y+1");
            y = (3*y + 1) / 2;
        }
    } while (y >= x);
    t += memo.at(y).time;
    e += memo.at(y).falls;
    if (t > UINT16_MAX || e > t) throw std::overflow_error("counts");
    return {std::uint16_t(t), std::uint16_t(e)};
}

int main(int argc, char** argv) {
    int bits = argc == 2 ? std::atoi(argv[1]) : 18;
    if (argc > 2 || bits < 1 || bits > 28) {
        std::cerr << "Use a bit length from 1 through 28.\n";
        return 2;
    }
    std::vector<Counts> memo(2, {0, 0});
    memo.reserve(1u << bits);
    std::cout << "k max_time max_falls max_balance defect time_start falls_start balance_start\n";
    for (int k = 1; k <= bits; ++k) {
        Best time, falls, balance;
        for (unsigned x = 1u << (k-1); x < (1u << k); ++x) {
            if (x != 1) memo.push_back(row(x, memo));
            Counts c = memo.at(x);
            time.offer(c.time, x);
            falls.offer(c.falls, x);
            balance.offer(c.time - 2*c.falls, x);
        }
        std::cout << k << ' ' << time.score << ' ' << falls.score << ' '
                  << balance.score << ' ' << 2*falls.score + balance.score - time.score
                  << ' ' << time.start << ' ' << falls.start << ' ' << balance.start << '\n';
    }
}
