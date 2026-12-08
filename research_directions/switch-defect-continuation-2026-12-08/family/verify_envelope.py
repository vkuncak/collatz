#!/usr/bin/env python3
"""Independent exact finite controls for ENVELOPE_EXCLUSION.md.

The accompanying written proofs establish the uniform statements. These
checks enumerate positive compositions, including clipped envelopes and
non-pair prefixes, and compare recurrence-derived offsets with the formulas.
No frozen receipt is rewritten and no Lean verification is claimed.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PREFIX = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
ALPHA, BETA = F(7159, 10000), F(36341, 50000)
CHECKS = Counter()


def check(value, label):
    if not value:
        raise AssertionError(label)
    CHECKS[label] += 1


def compositions(total, length):
    if length == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - length + 2):
        for tail in compositions(total - first, length - 1):
            yield (first,) + tail


def sums(word):
    result = [0]
    for value in word:
        result.append(result[-1] + value)
    return result


def word_from_sums(cumulative):
    return tuple(b - a for a, b in zip(cumulative, cumulative[1:]))


def numerator(word):
    """Affine recurrence, independent of the cumulative-coordinate sum."""
    total, affine = 0, 0
    for exponent in word:
        affine = 3 * affine + (1 << total)
        total += exponent
    return affine


def endpoint_offset(word):
    return F(numerator(word), 1 << sum(word))


def qenv(m):
    return (36341 * (m - 1) + 2270000 + 108476) // 108477


def ceil_three_halves(h):
    return (3 * h + 1) // 2


def fraction_record(value):
    scale = 10**12
    floor = value.numerator * scale // value.denominator
    return {"numerator": str(value.numerator), "denominator": str(value.denominator),
            "floor_scaled_1e12": str(floor), "strict_upper_scaled_1e12": str(floor + 1)}


def exhaustive_extrema():
    counts = Counter()
    for exponent in (5, 12):
        base_floor = (3**exponent).bit_length() - 1
        for delta in (1, 3, 4):
            shift = base_floor - delta
            for m in range(3, 8):
                upper = [(3 ** (exponent + i)).bit_length() - 1 - shift
                         for i in range(m + 1)]
                total = upper[-1]
                feasible = []
                for word in compositions(total, m):
                    positions = sums(word)
                    counts["compositions_enumerated"] += 1
                    if all(positions[i] <= upper[i] for i in range(1, m + 1)):
                        feasible.append((word, positions, numerator(word)))
                        counts["barrier_feasible_compositions"] += 1
                lam = F(3**m, 1 << total)
                for q in range(1, (m - 1) // 2 + 1):
                    d = 2*q
                    tail = sum((F(3 ** (m - 1 - i) * (1 << upper[i]), 1 << total)
                                for i in range(d + 1, m)), F())
                    for allowance in range(delta + 2):
                        cap = [allowance + ceil_three_halves(i) for i in range(1, d + 1)]
                        permitted = [(w, pos, num) for w, pos, num in feasible
                                     if all(pos[i] <= cap[i-1] for i in range(1, d+1))]
                        check(bool(permitted), "every_envelope_family_nonempty")
                        maximal = [0] + [min(upper[i], cap[i-1]) for i in range(1, d+1)] + upper[d+1:]
                        maximizing_word = word_from_sums(maximal)
                        expected = numerator(maximizing_word)
                        check(all(v >= 1 for v in maximizing_word), "attaining_word_positive")
                        check(max(num for _, _, num in permitted) == expected,
                              "independently_enumerated_general_maximum")
                        coordinate_value = lam/3 + sum(
                            (F(3 ** (m - 1 - i) * (1 << maximal[i]), 1 << total)
                             for i in range(1, d+1)), F()) + tail
                        check(F(expected, 1 << total) == coordinate_value,
                              "general_clipped_formula_matches_recurrence")
                        if allowance <= delta - 1:
                            closed = lam/3 + F(20, 3)*lam*(1 << allowance)*(1-F(8,9)**q) + tail
                            check(all(maximal[i] == cap[i-1] for i in range(1,d+1)),
                                  "safe_allowance_has_no_clipping")
                            check(closed == F(expected, 1 << total),
                                  "closed_maximum_matches_enumeration")
                            check(maximizing_word[:d] == (allowance+2, 1) + (2,1)*(q-1),
                                  "closed_attaining_word")
                        if any(cap[i-1] > upper[i] for i in range(1,d+1)):
                            counts["clipped_families"] += 1
                        counts["envelope_families"] += 1
                        counts["envelope_feasible_compositions"] += len(permitted)
                        counts["non_pair_members"] += sum(
                            any(w[i:i+2] not in ((1,2),(2,1)) for i in range(0,d,2))
                            for w, _, _ in permitted)
    check(counts["clipped_families"] > 0, "clipping_exercised")
    check(counts["non_pair_members"] > 0, "strict_extension_exercised")
    return {"base_exponents": [5,12], "initial_slacks": [1,3,4],
            "length_range": [3,7], "counts": dict(counts)}


def hypotheses_and_constants():
    check(ALPHA + 2*BETA == F(108477,50000), "rotation_slope")
    check(F(2,3)*F(227,5)-F(3,5) == F(89,3), "effective_margin")
    check(F(3,2)*(F(59,3)+F(3,5)) == F(152,5), "source_specific_margin")
    check(F(152,5)+F(28,56) == F(309,10), "old_threshold_at_D_zero")
    check(F(227,5)*50000 == 2270000, "threshold_numerator")
    a, b = F(36341,108477), F(2233659,108477)
    threshold = (2*b+F(11,4))/(F(3,4)-2*a)
    check(threshold == F(19062519,34703) < 550, "proved_cut_threshold")
    check(a*330+b+1 < F(329,2) and a < F(1,2), "domain_at_330_and_slope")
    rows = []
    for m in [330, 549, *range(550,571), 3084, 10**6, 2**100]:
        q = qenv(m)
        margin = (ALPHA+2*BETA)*q-BETA*(m-1)
        check(margin >= F(227,5), "rounded_threshold_sufficient")
        check(margin-(ALPHA+2*BETA) < F(227,5), "threshold_minimal_for_bound")
        check(q <= (m-1)//2, "trailing_valuation_domain")
        if m >= 550:
            check(2*q <= 3*m//4, "declared_cut_fit")
        rows.append({"m": str(m), "qenv": str(q), "cut": str(3*m//4)})
    # A final-only cap allows a frontloaded word whose offset exceeds the
    # all-prefix maximum, even while every formal barrier is retained.
    exponent, delta, m, q = 5, 5, 7, 3
    shift = (3**exponent).bit_length()-1-delta
    upper = [(3**(exponent+i)).bit_length()-1-shift for i in range(m+1)]
    word = (4,1,1,1,1,1,upper[-1]-9)
    positions = sums(word)
    high = [0]+[ceil_three_halves(i) for i in range(1,7)]+[upper[-1]]
    check(positions[6] == 9, "final_only_total_bound")
    check(all(positions[i] <= upper[i] for i in range(m+1)), "final_only_barriers")
    check(positions[1] > ceil_three_halves(1), "final_only_violates_early_envelope")
    check(endpoint_offset(word) > endpoint_offset(word_from_sums(high)),
          "final_only_cap_cannot_replace_all_prefix_hypothesis")
    return {"cut_sufficient_m":550, "cut_affine_threshold":str(threshold),
            "integer_controls":rows,
            "final_only_countercontrol":{"word":word,"cumulative":positions,
                "envelope_maximum":fraction_record(endpoint_offset(word_from_sums(high))),
                "final_only_value":fraction_record(endpoint_offset(word))}}


def residual_base():
    L, p, t = 163, len(PREFIX), sum(PREFIX)
    n, T0 = 17*L//8, L+7
    m = n-p
    upper = [(3**(L+i+2)).bit_length()-1-T0 for i in range(n+1)]
    total, delta = upper[n]-t, upper[p]-t
    lam = F(3**m,1<<total)
    gamma = F(3**(L+n+2),1<<(T0+upper[n]))
    gammap = F(3**(L+p+2),1<<(T0+t))
    source = (3**(L+2)+13)//128
    source_check = source
    for value in PREFIX:
        check((3*source_check+1)%(1<<value) == 0,"base_prefix_integrality")
        source_check=(3*source_check+1)//(1<<value)
        check(source_check%2==1,"base_prefix_oddness")
    x = source_check
    full_max = [0]+[upper[p+i]-t for i in range(1,m+1)]
    A = endpoint_offset(word_from_sums(full_max))
    a,c = 1+lam,F(62,3)*gamma
    W=A-c-a
    lower,high = a+W/3,a+2*W/3
    Y=(lam*x+lower).__ceil__()
    while Y%2==0 or Y%3==0:
        Y+=1
    candidate_offset=Y-lam*x
    check(delta==65 and delta-1==64,"base_source_slack")
    check((1<<(delta-1))/gammap<F(1,2),"base_allowance_ratio")
    check(qenv(m)==132,"base_uniform_threshold")
    check(W>0 and lower<=candidate_offset<=high,"base_eligible_central_candidate")
    target=(1<<L)-1
    check(Y>=target,"base_original_target")
    rows=[]
    for allowance in (0,1,delta-1,delta,delta+1):
        first_real=None
        first_integer=None
        for q in range(1,(m-1)//2+1):
            d=2*q
            positions=[0]+[min(upper[p+i]-t,allowance+ceil_three_halves(i))
                           for i in range(1,d+1)]+[upper[p+i]-t for i in range(d+1,m+1)]
            word=word_from_sums(positions)
            value=endpoint_offset(word)
            if first_real is None and value<lower:
                first_real=q
            if first_integer is None and value<candidate_offset:
                first_integer=q
            if allowance<=delta-1:
                tail=sum((F(3**(m-1-i)*(1<<(upper[p+i]-t)),1<<total)
                          for i in range(d+1,m)),F())
                closed=lam/3+F(20,3)*lam*(1<<allowance)*(1-F(8,9)**q)+tail
                check(value==closed,"base_exact_closed_formula")
            if q in (123,124,125,130,131,132,133):
                y=F(x)
                for val in word:
                    y=(3*y+1)/(1<<val)
                    check(y>=target,"base_formal_rational_original_target_guard")
                check(y==lam*x+value,"base_direct_endpoint_recurrence")
                rows.append({"D":allowance,"q":q,"max_minus_band_lower":fraction_record(value-lower),
                             "max_minus_first_candidate":fraction_record(value-candidate_offset)})
            if q>=qenv(m) and allowance<=delta-1:
                check(value<lower,"base_uniform_theorem_consequence")
        rows.append({"D":allowance,"first_real_exclusion":first_real,
                     "first_integer_exclusion":first_integer})
    return {"r":4,"L":L,"m":m,"delta":delta,"Dmax":delta-1,"qenv":qenv(m),
            "candidate":str(Y),"gamma_p":fraction_record(gammap),"endpoint_controls":rows,
            "scope":"Formal endpoints retain rational target inequalities; full prescribed-source filters are not inferred."}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--output",type=Path,default=HERE/"envelope_receipt.json")
    args=parser.parse_args()
    receipt={"status":"pass","proof_scope":"Exact finite controls, separate from the uniform written proofs.",
             "exhaustive":exhaustive_extrema(),"constants":hypotheses_and_constants(),
             "base_r4":residual_base()}
    receipt["checks"]={"total":sum(CHECKS.values()),"by_label":dict(CHECKS)}
    sources=[HERE/"ENVELOPE_EXCLUSION.md",Path(__file__),
             ROOT/"research_directions/occupation-and-switch-extensions-2026-12-08/LONG_SWITCH_EXCLUSION.md",
             ROOT/"research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md"]
    receipt["sources"]={str(path.relative_to(ROOT)):sha256(path.read_bytes()).hexdigest() for path in sources}
    args.output.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({"status":"pass","assertions":sum(CHECKS.values()),
                      "exhaustive":receipt["exhaustive"]["counts"],
                      "receipt":str(args.output.relative_to(ROOT))},indent=2))


if __name__=="__main__":
    main()
