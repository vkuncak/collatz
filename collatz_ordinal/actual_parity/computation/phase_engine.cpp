// Exact actual Collatz phases using GMP. See trajectories.py for certification.
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using U64 = std::uint64_t;
using U128 = unsigned __int128;

static U128 parse128(const std::string &s) {
    U128 value = 0;
    for (char c : s) {
        if (c < '0' || c > '9') throw std::runtime_error("invalid integer");
        value = 10 * value + (c - '0');
    }
    return value;
}

static void varint(std::ofstream &out, U64 n) {
    while (n >= 128) { out.put(static_cast<char>((n & 127) | 128)); n >>= 7; }
    out.put(static_cast<char>(n));
}

static void write_integer(const std::string &path, const mpz_class &value) {
    std::vector<unsigned char> bytes((mpz_sizeinbase(value.get_mpz_t(), 2) + 7) / 8);
    size_t count = 0;
    mpz_export(bytes.data(), &count, 1, 1, 1, 0, value.get_mpz_t());
    std::ofstream out(path, std::ios::binary);
    out.write(reinterpret_cast<const char *>(bytes.data()), count);
}

static void odd_run(mpz_class &value, U64 a) {
    mpz_add_ui(value.get_mpz_t(), value.get_mpz_t(), 1);
    mpz_fdiv_q_2exp(value.get_mpz_t(), value.get_mpz_t(), a);
    if (a <= 40) {
        unsigned long multiplier = 1;
        for (U64 i = 0; i < a; ++i) multiplier *= 3;
        mpz_mul_ui(value.get_mpz_t(), value.get_mpz_t(), multiplier);
    } else {
        mpz_class multiplier;
        mpz_ui_pow_ui(multiplier.get_mpz_t(), 3, a);
        mpz_mul(value.get_mpz_t(), value.get_mpz_t(), multiplier.get_mpz_t());
    }
    mpz_sub_ui(value.get_mpz_t(), value.get_mpz_t(), 1);
}

struct Event {
    bool found = false;
    U64 step = 0, odds = 0, bits = 0, phase = 0, even_used = 0;
    mpz_class state;
};

static void emit_event(const char *name, const Event &event) {
    std::cout << '"' << name << "\":{\"found\":" << (event.found ? "true" : "false");
    if (event.found)
        std::cout << ",\"step\":" << event.step << ",\"odds\":" << event.odds
                  << ",\"state_bits\":" << event.bits << ",\"phase\":" << event.phase
                  << ",\"even_used\":" << event.even_used;
    std::cout << '}';
}

int main(int argc, char **argv) {
    try {
        if (argc != 7) throw std::runtime_error("r prefix alpha_lo alpha_hi step_cap seconds_cap");
        U64 r = std::stoull(argv[1]);
        std::string prefix = argv[2];
        U128 alpha_lo = parse128(argv[3]), alpha_hi = parse128(argv[4]);
        U64 step_cap = std::stoull(argv[5]);
        double seconds_cap = std::stod(argv[6]);
        if (r < 1 || r > 14) throw std::runtime_error("supported resource range is 1<=r<=14");
        U64 power = 1;
        for (U64 i = 0; i < r; ++i) power *= 3;
        U64 L = 2 * power + 1, canonical_step = L + 6, tail_step = 4 * L + 6;
        U64 tail4_step = 5 * L + 6;
        mpz_class N = 0;
        mpz_setbit(N.get_mpz_t(), L);
        --N;
        mpz_class state = N, canonical_expected, scratch;
        Event crossing, descent, canonical, tail, tail4;
        U64 t = 0, s = 0, phases = 0, max_state_bits = L, max_odd_after_first = 0;
        U64 max_even = 0, exact_power_fallbacks = 0;
        std::ofstream runs(prefix + ".runs", std::ios::binary);
        runs.write("CPH1", 4); varint(runs, r); varint(runs, L);
        auto started = std::chrono::steady_clock::now();
        std::string status = "complete";

        auto capture = [&](Event &event, U64 when, U64 odds, const mpz_class &value,
                           U64 phase, U64 even_used) {
            event.found = true; event.step = when; event.odds = odds; event.state = value;
            event.bits = mpz_sizeinbase(value.get_mpz_t(), 2);
            event.phase = phase; event.even_used = even_used;
        };
        auto ceil_alpha = [&](U64 odds) -> U64 {
            U64 low = static_cast<U64>((alpha_lo * odds) >> 64);
            U64 high = static_cast<U64>((alpha_hi * odds) >> 64);
            if (low == high) return low + 1;
            ++exact_power_fallbacks;
            mpz_class power3;
            mpz_ui_pow_ui(power3.get_mpz_t(), 3, odds);
            return mpz_sizeinbase(power3.get_mpz_t(), 2);
        };

        while (!(crossing.found && descent.found && tail.found && tail4.found)) {
            if (!mpz_odd_p(state.get_mpz_t())) throw std::runtime_error("phase starts even");
            U64 a = mpz_scan0(state.get_mpz_t(), 0);
            if (phases > 0) max_odd_after_first = std::max(max_odd_after_first, a);
            ++phases;
            U64 before_t = t, before_s = s;
            for (auto item : {std::make_pair(&canonical, canonical_step), std::make_pair(&tail, tail_step),
                              std::make_pair(&tail4, tail4_step)}) {
                if (!item.first->found && before_t < item.second && item.second <= before_t + a) {
                    scratch = state;
                    odd_run(scratch, item.second - before_t);
                    capture(*item.first, item.second, before_s + item.second - before_t,
                            scratch, phases, 0);
                }
            }
            odd_run(state, a);
            t += a; s += a;
            max_state_bits = std::max<U64>(max_state_bits, mpz_sizeinbase(state.get_mpz_t(), 2));
            if (phases == 1) {
                canonical_expected = state + 1;
                canonical_expected *= 9;
                canonical_expected += (r % 2 ? 29 : 13);
                if (!mpz_divisible_2exp_p(canonical_expected.get_mpz_t(), 6))
                    throw std::runtime_error("canonical formula not integral");
                canonical_expected >>= 6;
            }
            U64 b = mpz_scan1(state.get_mpz_t(), 0);
            if (a == 0 || b == 0) throw std::runtime_error("empty complete phase");
            max_even = std::max(max_even, b);
            varint(runs, a); varint(runs, b);

            if (!crossing.found) {
                U64 threshold = ceil_alpha(s);
                if (threshold <= t) throw std::runtime_error("coefficient crossed before even block");
                if (threshold <= t + b) {
                    U64 used = threshold - t;
                    scratch = state >> used;
                    capture(crossing, threshold, s, scratch, phases, used);
                }
            }
            for (auto item : {std::make_pair(&canonical, canonical_step), std::make_pair(&tail, tail_step),
                              std::make_pair(&tail4, tail4_step)}) {
                if (!item.first->found && t < item.second && item.second <= t + b) {
                    scratch = state >> (item.second - t);
                    capture(*item.first, item.second, s, scratch, phases, item.second - t);
                }
            }
            if (!descent.found) {
                U64 end_bits = mpz_sizeinbase(state.get_mpz_t(), 2) - b;
                if (end_bits <= L) {
                    scratch = state >> b;
                    if (scratch < N) {
                        U64 used = mpz_sizeinbase(state.get_mpz_t(), 2) - L;
                        scratch = state >> used;
                        if (scratch >= N) { ++used; scratch >>= 1; }
                        if (used < 1 || used > b || scratch >= N)
                            throw std::runtime_error("invalid first descent location");
                        capture(descent, t + used, s, scratch, phases, used);
                    }
                }
            }
            state >>= b;
            t += b;
            if (canonical.found && canonical.state != canonical_expected)
                throw std::runtime_error("actual canonical checkpoint mismatch");
            if (canonical.found && canonical.odds != L + 2)
                throw std::runtime_error("canonical odd count mismatch");
            if (t >= step_cap) { status = "step_cap"; break; }
            if (phases % 10000 == 0) {
                double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
                if (elapsed > seconds_cap) { status = "time_cap"; break; }
                if (phases % 100000 == 0)
                    std::cerr << "r=" << r << " phases=" << phases << " steps=" << t
                              << " seconds=" << elapsed << '\n';
            }
        }
        runs.close();
        bool coefficient_power_check = false, crossing_is_descent = false, threshold_check = false;
        if (crossing.found) {
            mpz_class p3;
            mpz_ui_pow_ui(p3.get_mpz_t(), 3, crossing.odds);
            coefficient_power_check = mpz_sizeinbase(p3.get_mpz_t(), 2) == crossing.step;
            crossing_is_descent = crossing.state < N;
            mpz_class gap = 0;
            mpz_setbit(gap.get_mpz_t(), crossing.step);
            gap -= p3;
            mpz_class right = p3 / 3;
            right *= crossing.odds;
            mpz_class left = (gap << L) - gap;
            threshold_check = left > right;
            if (!coefficient_power_check) throw std::runtime_error("exact crossing power check failed");
        }
        if (canonical.found) write_integer(prefix + ".canonical.bin", canonical.state);
        if (tail.found) write_integer(prefix + ".tail3L.bin", tail.state);
        if (tail4.found) write_integer(prefix + ".tail4L.bin", tail4.state);
        if (crossing.found) write_integer(prefix + ".crossing.bin", crossing.state);
        if (descent.found) write_integer(prefix + ".descent.bin", descent.state);
        std::cout << "{\"r\":" << r << ",\"L\":" << L << ",\"status\":\"" << status
                  << "\",\"recorded_steps\":" << t << ",\"recorded_odds\":" << s
                  << ",\"maximal_phases\":" << phases << ",\"max_state_bits\":" << max_state_bits
                  << ",\"max_odd_run_after_initial\":" << max_odd_after_first
                  << ",\"max_even_run\":" << max_even
                  << ",\"exact_power_fallbacks\":" << exact_power_fallbacks
                  << ",\"crossing_power_check\":" << (coefficient_power_check ? "true" : "false")
                  << ",\"crossing_state_below_start\":" << (crossing_is_descent ? "true" : "false")
                  << ",\"start_exceeds_coarse_tau\":" << (threshold_check ? "true" : "false") << ',';
        emit_event("crossing", crossing); std::cout << ',';
        emit_event("descent", descent); std::cout << ',';
        emit_event("canonical", canonical); std::cout << ',';
        emit_event("tail3L", tail); std::cout << ',';
        emit_event("tail4L", tail4); std::cout << "}\n";
        return 0;
    } catch (const std::exception &error) {
        std::cerr << "error: " << error.what() << '\n'; return 1;
    }
}
