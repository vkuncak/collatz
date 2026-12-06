/* Independent replay: exactly one shortcut step per iteration. */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <gmp.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC,&t);
    return t.tv_sec+t.tv_nsec/1e9;
}

int main(int argc, char **argv) {
    if (argc != 7) return 2;
    uint64_t j=strtoull(argv[1],NULL,10), u=strtoull(argv[2],NULL,10);
    uint64_t expected_steps=strtoull(argv[3],NULL,10);
    uint64_t expected_odds=strtoull(argv[4],NULL,10);
    uint64_t expected_peak=strtoull(argv[5],NULL,10);
    mpz_t n,x;
    mpz_inits(n,x,NULL);
    mpz_set_ui(n,36*u+1);
    mpz_mul_2exp(n,n,6*j+2);
    mpz_sub_ui(n,n,13);
    mpz_divexact_ui(n,n,9);
    mpz_set(x,n);
    uint64_t k=0,odds=0,peak=mpz_sizeinbase(n,2);
    double began=now();
    while(k<expected_steps) {
        if(mpz_odd_p(x)) {
            mpz_mul_ui(x,x,3);
            mpz_add_ui(x,x,1);
            ++odds;
        }
        mpz_tdiv_q_2exp(x,x,1);
        ++k;
        uint64_t b=mpz_sizeinbase(x,2);
        if(b>peak) peak=b;
        if(mpz_cmp(x,n)<0) break;
    }
    int correct=mpz_cmp(x,n)<0 && k==expected_steps && odds==expected_odds && peak==expected_peak;
    FILE *out=fopen(argv[6],"w");
    if(!out) return 3;
    mpz_out_str(out,16,x);
    fputc('\n',out);
    fclose(out);
    printf("{\"j\":%"PRIu64",\"u\":%"PRIu64",\"independent_elementary_replay\":%s,"
           "\"shortcut_steps\":%"PRIu64",\"odd_steps\":%"PRIu64","
           "\"maximum_bits\":%"PRIu64",\"elapsed_seconds\":%.6f}\n",
           j,u,correct?"true":"false",k,odds,peak,now()-began);
    mpz_clears(n,x,NULL);
    return correct?0:1;
}
