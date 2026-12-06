/* Exact search on n = (2^(6j+2) * (36u+1) - 13) / 9.
 * GMP integers only; no floating arithmetic enters the trajectory.
 * Compile: gcc -O3 -Wall -Wextra reset_search.c -lgmp -o reset_search
 * Usage: reset_search j u max_seconds max_phases [endpoint_hex_file|-] [converge]
 * Each phase contains all consecutive odd shortcut steps, followed by
 * all consecutive even steps. A final phase is clipped to FIRST descent.
 * This is a finite search; a budget result is not a counterexample.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <gmp.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec / 1e9;
}

int main(int argc, char **argv) {
    if (argc < 5 || argc > 7) {
        fprintf(stderr, "usage: %s j u max_seconds max_phases [endpoint_hex_file|-] [converge]\n", argv[0]);
        return 2;
    }
    uint64_t j = strtoull(argv[1], NULL, 10);
    uint64_t u = strtoull(argv[2], NULL, 10);
    double seconds = strtod(argv[3], NULL);
    uint64_t cap = strtoull(argv[4], NULL, 10);
    if (!j || j > (UINT64_MAX - 2) / 6 || u > (UINT64_MAX - 1) / 36 || seconds <= 0 || !cap) return 2;
    int converge = argc == 7 && strcmp(argv[6], "converge") == 0;
    if (argc == 7 && !converge) return 2;
    mpz_t n, x, t, y, z, p, anchor, q, threshold;
    mpz_inits(n, x, t, y, z, p, anchor, q, threshold, NULL);
    mpz_set_ui(n, 36*u+1);
    mpz_mul_2exp(n, n, 6*j+2);
    mpz_sub_ui(n, n, 13);
    if (!mpz_divisible_ui_p(n, 9)) return 3;
    mpz_divexact_ui(n, n, 9);
    if (converge) mpz_set_ui(threshold, 2); else mpz_set(threshold, n);
    mpz_set(x, n);
    mpz_set(anchor, n);
    uint64_t phase = 0, steps = 0, odds = 0;
    uint64_t max_bits = mpz_sizeinbase(n, 2), input_bits = max_bits;
    uint64_t power = 1, cycle_length = 0, max_odd_run = 0, max_even_run = 0;
    const char *status = "phase_budget";
    double began = now();
    for (; phase < cap;) {
        if ((phase & 255) == 0 && now() - began >= seconds) {
            status = "time_budget";
            break;
        }
        /* For odd x: C^h(x)=3^h ((x+1)/2^h)-1, h=v2(x+1). */
        mpz_add_ui(t, x, 1);
        mp_bitcnt_t h = mpz_scan1(t, 0);
        mpz_tdiv_q_2exp(t, t, h);
        if (h <= 39) {
            unsigned long small = 1;
            for (mp_bitcnt_t i=0; i<h; ++i) small *= 3;
            mpz_mul_ui(y, t, small);
        } else {
            mpz_ui_pow_ui(p, 3, h);
            mpz_mul(y, t, p);
        }
        mpz_sub_ui(y, y, 1);
        mp_bitcnt_t e = mpz_scan1(y, 0);
        mpz_tdiv_q_2exp(z, y, e);
        ++phase;
        odds += h;
        if (h > max_odd_run) max_odd_run = h;
        if (e > max_even_run) max_even_run = e;
        uint64_t bits = mpz_sizeinbase(y, 2);
        if (bits > max_bits) max_bits = bits;
        if (mpz_cmp(z, threshold) < 0) {
            /* No odd-run checkpoint can descend. Find least even shift. */
            mpz_fdiv_q(q, y, threshold);
            mp_bitcnt_t crossing = mpz_sizeinbase(q, 2);
            if (crossing < 1 || crossing > e) return 4;
            mpz_tdiv_q_2exp(x, y, crossing);
            steps += h + crossing;
            status = converge ? "converged_to_one" : "first_descent";
            break;
        }
        steps += h + e;
        mpz_set(x, z);
        ++cycle_length;
        if (mpz_cmp(x, anchor) == 0) {
            status = "cycle";
            break;
        }
        if (cycle_length == power) {
            mpz_set(anchor, x);
            power *= 2;
            cycle_length = 0;
        }
    }
    if (argc >= 6 && strcmp(argv[5], "-") != 0) {
        FILE *out = fopen(argv[5], "w");
        if (!out) return 5;
        mpz_out_str(out, 16, x);
        fputc('\n', out);
        fclose(out);
    }
    printf("{\"j\":%"PRIu64",\"u\":%"PRIu64",\"core\":%"PRIu64","
           "\"status\":\"%s\",\"input_bits\":%"PRIu64",\"phases\":%"PRIu64","
           "\"shortcut_steps\":%"PRIu64",\"odd_steps\":%"PRIu64","
           "\"maximum_bits\":%"PRIu64",\"endpoint_bits\":%zu,"
           "\"maximum_odd_run\":%"PRIu64",\"maximum_even_run\":%"PRIu64","
           "\"cycle_phase_period\":%"PRIu64",\"elapsed_seconds\":%.6f}\n",
           j,u,36*u+1,status,input_bits,phase,steps,odds,max_bits,
           mpz_sizeinbase(x,2),max_odd_run,max_even_run,
           strcmp(status,"cycle")==0 ? cycle_length : 0,now()-began);
    mpz_clears(n,x,t,y,z,p,anchor,q,threshold,NULL);
    return 0;
}
