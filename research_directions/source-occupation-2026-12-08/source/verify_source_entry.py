#!/usr/bin/env python3
"""Exact finite controls for source-time deductions; not a proof of Yu."""
from collections import Counter
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
C = 2 * 10**16
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
counts = Counter()


def check(test, category):
    assert test, category
    counts[category] += 1


def compositions(total):
    if total == 0:
        yield ()
    else:
        for first in range(1, total + 1):
            for rest in compositions(total - first):
                yield (first,) + rest


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def shortcut(x):
    return (3*x + 1)//2 if x & 1 else x//2


def log_unit_interval(x, terms=14):
    """Rational enclosure of ln(x) for 1 <= x <= 2."""
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    lo = 2*sum((t**(2*k+1)/Q(2*k+1) for k in range(terms)), Q(0))
    tail = 2*t**(2*terms+1)/(Q(2*terms+1)*(1-t*t))
    return lo, lo+tail


LN2_LO, LN2_HI = log_unit_interval(Q(2))


def log_integer_interval(x):
    power = x.bit_length()-1
    lo, hi = log_unit_interval(Q(x, 2**power))
    lo, hi = power*LN2_LO+lo, power*LN2_HI+hi
    # Outward dyadic rounding keeps later rational powers inexpensive.
    # Both endpoint comparisons remain exact; no binary float is used.
    scale = 2**80
    lower = (lo.numerator*scale)//lo.denominator
    upper = (hi.numerator*scale+hi.denominator-1)//hi.denominator
    return Q(lower, scale), Q(upper, scale)


def envelope_step(value, r):
    return (C//10)*value*(10*(r+1)+7*value.bit_length())-5


def max_integer_power_window(base, bound):
    value, h = 54, 0
    while value*base <= bound:
        value *= base
        h += 1
    return h, value


def main():
    check(sum(P) == 51 and len(P) == 16, 'certified_prefix_metadata')
    check(sum((Q(7, 10)**k/factorial(k) for k in range(5)), Q(0)) > 2,
          'ln_two_integer_envelope_certificate')
    check(sum((Q(4)**k/factorial(k) for k in range(14)), Q(0)) > 54,
          'ln_fifty_four_certificate')
    check(6*10**16 < 2**56 and 54 < 2**6 and 3**2 > 2**3,
          'integer_window_power_certificates')
    check(3**5 < 2**8, 'fixed_horizon_total_certificate')

    # Arbitrary exact odd cylinders test only clocks and terminal oddness.
    # The source-specific Yu theorem is NOT asserted on these substitutes.
    word_cases = 0
    for total in range(1, 11):
        for word in compositions(total):
            word_cases += 1
            b, s = 0, 0
            for a in word:
                b = 3*b + 2**s
                s += a
            modulus = 2**(s+1)
            z = ((2**s-b)*pow(3**len(word), -1, modulus)) % modulus
            check(z > 0 and z & 1, 'complete_odd_source_cylinder')
            x, y, elapsed, sofar = 2*z, z, 0, 0
            x = shortcut(x)
            elapsed += 1
            check(x == y and elapsed == 1, 'initial_halving_clock')
            for a in word:
                check(elapsed == 1+sofar and x == y, 'odd_checkpoint_clock')
                check(v2(3*y+1) == a, 'exact_word_valuation')
                following = (3*y+1)//2**a
                old_v = sofar+3
                x = shortcut(x)
                elapsed += 1
                start = elapsed
                for _ in range(a-1):
                    check(x % 2 == 0, 'even_run_interior')
                    x = shortcut(x)
                    elapsed += 1
                sofar += a
                y = following
                check(x == y and x & 1, 'terminal_oddness')
                check(start == old_v-1, 'run_start_clock')
                check(start+(a-1)+6 == sofar+7, 'yu_left_side_clock')
                check(start+1 == old_v, 'yu_right_side_clock')
                check(elapsed == 1+sofar, 'completed_valuation_clock')

    # Exact logarithmic enclosures certify finite refined-window floors.
    # The universal bound is proved in the note, not by this parameter list.
    parameter_cases = list(range(4, 257)) + [512, 1024, 2048]
    finite_windows = []
    envelope_steps = 0
    for r in parameter_cases:
        ar = 3**r+21
        ln_lo, ln_hi = log_integer_interval(ar)
        check(ln_hi < 2*(r+1), 'logarithmic_window_majorant')
        dlo, dhi = C*(r+1+ln_lo), C*(r+1+ln_hi)
        h_lower, value = max_integer_power_window(dhi, ar)
        # The bounds must identify the same floor, not use a float guess.
        check(54*dlo**(h_lower+1) > ar, 'refined_window_floor_separation')
        check(value <= ar, 'refined_window_power_certificate')
        coarse = (3*r-12)//(112+2*r.bit_length())
        db = 6*10**16*(r+1)
        hb, _ = max_integer_power_window(db, ar)
        check(0 <= coarse <= hb <= h_lower < r, 'nested_window_bounds')
        check(54*db**coarse < ar, 'all_integer_window_certificate')
        check(2*(6+(56+r.bit_length())*coarse) <= 3*r,
              'integer_window_exponent_budget')
        check(2**(r.bit_length()-1) < r+1 <= 2**r.bit_length(),
              'parameter_bit_length_identity')

        # The integer recursive envelope may certify additional steps.
        mv, he = 54, 0
        while True:
            lv_lo, lv_hi = log_integer_interval(mv)
            nxt = envelope_step(mv, r)
            check(lv_hi < Q(7*mv.bit_length(), 10),
                  'integer_envelope_logarithm')
            check(nxt+5 > C*mv*(r+1+lv_hi),
                  'integer_envelope_strict_rounding')
            check(nxt > mv, 'integer_envelope_growth')
            envelope_steps += 1
            if nxt >= ar:
                break
            mv, he = nxt, he+1
        finite_windows.append({'r':r, 'refined_H':h_lower,
                               'integer_h':coarse, 'envelope_steps_below_A':he})

    first_r = 4+2**54
    first_h = (3*first_r-12)//(112+2*first_r.bit_length())
    check(first_h == 243437817695702, 'first_nonbase_window_count')
    check(first_h+16 == 243437817695718,
          'first_nonbase_last_certified_index')
    check(first_h+17 == 243437817695719,
          'first_nonbase_next_unexcluded_index')

    # Fixed-horizon integer barrier budgets, independent of actualness.
    for L in range(163, 1025):
        n = 17*L//8
        un = (3**(L+n+2)).bit_length()-1-L-7
        check(un < 4*L, 'fixed_horizon_barrier_total')
    for r in range(4, 10):
        L, ar = 2*3**r+1, 3**r+21
        for i in (0,16,17,18,32):
            ui = (3**(L+i+2)).bit_length()-1-L-7
            check(2*ui > L+3*i-10, 'barrier_rational_lower_bound')
            if i >= 17:
                check(ui > ar, 'shallow_threshold_separation')
        check(16+r < 17*L//8, 'early_window_inside_horizon')

    # The complete only-base source is small enough for a direct replay.
    r = 4
    L = 2*3**r+1
    numerator = 3**(L+2)+13
    check(numerator % 128 == 0, 'base_source_integrality')
    z = numerator//128
    check(z & 1, 'base_source_oddness')
    y, word, totals = z, [], [0]
    for _ in range(17):
        a = v2(3*y+1)
        word.append(a)
        totals.append(totals[-1]+a)
        y = (3*y+1)//2**a
    check(tuple(word[:16]) == P and totals[16] == 51,
          'actual_base_certified_prefix')
    check(word[16] == 2, 'actual_base_next_valuation')
    required = (3**(L+19)).bit_length()-1-L-59
    check(required == 66 and required > 3**r-31,
          'base_immediate_slack_one_requirement')
    check(word[16] != required, 'base_immediate_slack_one_exclusion')
    check(1+totals[16] == 52 and 2+totals[16] == 53,
          'base_immediate_entry_clock')

    coefficient = 1080000000000000000
    margin = 3**42-31-coefficient*(42+5)
    check(margin == 58658989131512359178 > 0, 'r42_exclusion_margin')
    for r in range(42, 257):
        f = 3**r-31-coefficient*(r+5)
        fp = 3**(r+1)-31-coefficient*(r+6)
        check(f > 0 and fp-3*f == 62+coefficient*(2*r+9) > 0,
              'exponential_linear_propagation')

    # These are logical controls on the scalar bound, not actual paths.
    for r in range(4, 65):
        L = 2*3**r+1
        minimum_v = max(54, (4*L+7+C*(r+1)-1)//(C*(r+1)))
        check(C*minimum_v*(r+1) >= 4*L+7, 'late_redundancy_threshold')
        for value in (54,55,127,1024,minimum_v):
            for a in (1,2,3):
                check(value+a+4 < C*value*(r+1),
                      'bounded_valuation_scalar_admissibility')

    bindings = [
        HERE/'CHAT_PROVENANCE.md',
        HERE/'SOURCE_TIME_AND_SHALLOW_ENTRY.md',
        HERE/'report_fragment.tex',
        Path(__file__).resolve(),
        ROOT/'research_directions/structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md',
        ROOT/'research_directions/source-contract-tests-2026-12-08/FINITE_DECODER_OBSTRUCTION.md',
        ROOT/'research_directions/source-cover-continuation-2026-12-08/cover/CANONICAL_CAP_COVERS.md',
    ]
    receipt = {
        'status':'passed', 'date':'2026-12-08',
        'assertions':sum(counts.values()), 'categories':dict(counts),
        'sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                  for p in bindings},
        'controls':{
            'positive_word_cylinders':word_cases,
            'finite_parameter_cases':len(parameter_cases),
            'integer_envelope_steps':envelope_steps,
            'representative_window_controls':[x for x in finite_windows
                                              if x['r'] in (4,42,64,128,256,512,1024,2048)],
            'first_nonbase_r':first_r,
            'first_nonbase_integer_window':first_h,
            'base_next_valuation':word[16],
            'base_formal_slack_one_requirement':required,
        },
        'external_input':{
            'inherited':'Audited Yu consequence, EFFECTIVE_RUNS.md equation (4).',
            'new_deep_input':False, 'verified_by_finite_controls':False,
        },
        'scope':[
            'Exact finite arithmetic and clock checks; the note proves uniform claims.',
            'Arbitrary source cylinders test clocks only, not the source-specific Yu inequality.',
            'No nonbase full trajectory was generated or replayed.',
            'No amortized occupation bound, cap cover, or central-band exclusion is proved.',
        ],
    }
    destination = HERE/'validation.json'
    destination.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'status':receipt['status'], 'assertions':receipt['assertions'],
                      'word_cylinders':word_cases,
                      'receipt':str(destination.relative_to(ROOT))}))


if __name__ == '__main__':
    main()
