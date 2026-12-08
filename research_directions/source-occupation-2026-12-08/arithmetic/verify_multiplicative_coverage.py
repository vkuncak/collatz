#!/usr/bin/env python3
"""Targeted exact controls for the new rank/coset extension.

These controls do not prove the imported unit theorem, construct nonbase
source trajectories, or turn a proposed coverage bound into a theorem.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import json
import math

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()


def check(condition, category):
    assert condition, category
    COUNTS[category] += 1


def exponents(value):
    value = Q(value)
    out = {}
    for integer, sign in ((abs(value.numerator), 1), (value.denominator, -1)):
        prime = 2
        while prime * prime <= integer:
            power = 0
            while integer % prime == 0:
                power += 1
                integer //= prime
            if power:
                out[prime] = out.get(prime, 0) + sign * power
            prime += 1
        if integer > 1:
            out[integer] = out.get(integer, 0) + sign
    return {p: e for p, e in out.items() if e}


def pair_vector(pair):
    return {(coordinate, prime): power
            for coordinate, value in enumerate(pair)
            for prime, power in exponents(value).items()}


def rank(vectors):
    columns = sorted({column for vector in vectors for column in vector})
    rows = [[Q(vector.get(column, 0)) for column in columns]
            for vector in vectors]
    pivot = 0
    for column in range(len(columns)):
        selected = next((i for i in range(pivot, len(rows)) if rows[i][column]), None)
        if selected is None:
            continue
        rows[pivot], rows[selected] = rows[selected], rows[pivot]
        divisor = rows[pivot][column]
        rows[pivot] = [x/divisor for x in rows[pivot]]
        for i in range(len(rows)):
            if i != pivot and rows[i][column]:
                factor = rows[i][column]
                rows[i] = [x-factor*y for x, y in zip(rows[i], rows[pivot])]
        pivot += 1
        if pivot == len(rows):
            break
    return pivot


def compositions(total):
    if total == 0:
        yield ()
    else:
        for first in range(1, total + 1):
            for tail in compositions(total - first):
                yield (first,) + tail


def word_data(word):
    b = w = 0
    for a in word:
        b = 3*b + 2**w
        w += a
    return len(word), w, b


def main():
    # Rank versus support is a real distinction; products and coefficients
    # are computed with independent exact Gaussian elimination.
    rank_cases = [[Q(30), Q(900), Q(27000)],
                  [Q(12), Q(18)], [Q(2), Q(3), Q(5)],
                  [Q(9, 4)], []]
    rank_records = []
    for generators in rank_cases:
        rho = rank([exponents(g) for g in generators])
        product_vectors = [pair_vector((g, 1)) for g in generators]
        product_vectors += [pair_vector((1, g)) for g in generators]
        check(rank(product_vectors) == 2*rho, "product_group_rank")
        for coefficients in ((Q(7), Q(-11)), (Q(4, 7), Q(-9, 7)),
                             (Q(9, 4), Q(-30)), (Q(1), Q(-1))):
            extended = rank(product_vectors + [pair_vector(coefficients)])
            check(extended <= 2*rho+1, "one_coefficient_pair_rank_cost")
        support = len({p for g in generators for p in exponents(g)})
        rank_records.append({"generators": [str(g) for g in generators],
                             "rank": rho, "support_size": support})
    check(rank_records[0]["rank"] == 1 and rank_records[0]["support_size"] == 3,
          "rank_strictly_below_prime_support")
    check(rank([pair_vector((30, 1)), pair_vector((1, 30)),
                pair_vector((7, -11))]) == 3,
          "coefficient_cost_can_be_necessary")

    # Complete terminal-odd words supply independent actual integer examples.
    # The new check is the coset-scaled equation, not the enormous unit count.
    centers = [Q(1), Q(5, 3)]
    representatives = [Q(2), Q(7, 5)]
    word_count = 0
    nonzero_equations = 0
    for total in range(1, 9):
        for word in compositions(total):
            word_count += 1
            ell, w, b = word_data(word)
            modulus = 2**(w+1)
            y = ((2**w-b)*pow(3**ell, -1, modulus)) % modulus
            yp = (3**ell*y+b)//2**w
            check(y % 2 == yp % 2 == 1, "terminal_odd_control")
            for c in centers:
                for cp in centers:
                    delta = Q(b) + 2**w*cp - 3**ell*c
                    if not delta:
                        continue
                    z = c.denominator*y+c.numerator
                    zp = cp.denominator*yp+cp.numerator
                    t = c.denominator*cp.denominator*delta
                    for lam in representatives:
                        for lamp in representatives:
                            g, gp = Q(z)/lam, Q(zp)/lamp
                            aa = 2**w*c.denominator*lamp/t
                            bb = -3**ell*cp.denominator*lam/t
                            check(aa*gp+bb*g == 1, "coset_scaled_unit_equation")
                            nonzero_equations += 1
    check(word_count == 2**8-1, "positive_word_dictionary_count")

    # A concrete all-one chain has six edges and stays in [N,17N).
    # In the quotient by <5>, every vertex is a distinct coset.
    shifted = [Q(2**9)*Q(3, 2)**h for h in range(7)]
    original_target = int(shifted[0])-1
    check(all(v.denominator == 1 and int(v) % 2 == 0 for v in shifted),
          "all_one_integer_chain")
    check(all(original_target <= v-1 < 17*original_target for v in shifted),
          "all_one_chain_height_range")
    for i in range(len(shifted)):
        for j in range(i+1, len(shifted)):
            ratio = shifted[j]/shifted[i]
            check(set(exponents(ratio)) == {2, 3}, "distinct_cosets_mod_power_of_five")
            check(rank([exponents(Q(5)), exponents(ratio)]) == 2,
                  "zero_chain_cannot_repeat_coset")
    check(rank([exponents(Q(9, 4)), exponents(Q(3, 2))]) == 1,
          "rational_power_closure_is_required")
    check(Q(3, 2)**2 == Q(9, 4), "direct_membership_is_insufficient")

    # Effective conditional threshold algebra, with no floating-point floors.
    a, b = Q(233093, 9000000), Q(21603677, 1000000)
    threshold_cases = 0
    for zero_bound in (1, 2, 3, 7, 19):
        for epsilon in (Q(1, zero_bound+1), Q(1, 2*(zero_bound+1)),
                        Q(1, 4*(zero_bound+1))):
            aa = (zero_bound+1)*epsilon
            d = max(1, math.ceil(Q(3*zero_bound)/(2*aa*a))-1)
            long_slope = Q(3*zero_bound, 4*(d+1))
            check(long_slope <= aa*a/2, "long_gap_allocation")
            for unit_budget in (1, 17, 1000):
                threshold = 2*(zero_bound*(1+unit_budget)+aa*b)/(aa*a)
                m = threshold.numerator//threshold.denominator + 1
                necessary_lhs = aa*(a*m-b)
                possible_rhs = zero_bound*(1+unit_budget)+long_slope*m
                check(necessary_lhs > possible_rhs, "effective_coverage_contradiction")
                threshold_cases += 1

    # Exact parameter conversion and strict integer rounding at boundary values.
    for r in (4, 7, 8, 41, 42, 288, 289, 833, 834, 900):
        power = 3**r
        m = 4*power-14+(2*power+1)//8
        check(m >= 4*power, "parameter_horizon_lower_bound")
        if r >= 8:
            check(m >= 20000, "short_return_threshold")
        if r >= 834:
            check(Q(3*r-866, 32) >= Q(r, 16)-1,
                  "nonbase_rank_rounding")
    check(3**2 > 2**3 and 500 < 2**9, "logarithm_comparison_controls")
    growth_examples = [(Q(0), Q(1, 32)), (Q(1, 8), Q(1, 32)),
                       (Q(1, 4), Q(1, 64))]
    for eta, gamma in growth_examples:
        check(2*eta+16*gamma < 1, "varying_coset_rank_budget")

    dependencies = [
        HERE / "MULTIPLICATIVE_COVERAGE.md", HERE / "report_fragment.tex", Path(__file__).resolve(),
        HERE.parent / "PROVENANCE.md",
        ROOT / "research_directions/source-cover-continuation-2026-12-08/NEAR_TARGET_PRIME_ESCAPE.md",
        ROOT / "research_directions/source-cover-continuation-2026-12-08/source/SHALLOW_PRIME_SUPPORT.md",
        ROOT / "research_directions/source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md",
    ]
    receipt = {
        "status": "passed", "date": "2026-12-08",
        "scope": "Targeted exact finite controls for rank/coset extensions; ordinary proofs and imported theorems are separate.",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "positive_words": word_count, "nonzero_coset_equations": nonzero_equations,
        "effective_threshold_cases": threshold_cases, "rank_examples": rank_records,
        "sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in dependencies},
        "limitations": ["No new proof of the Beukers--Schlickewei or Rhin input.",
                        "No source-dependent coverage upper or lower estimate.",
                        "No nonbase actual trajectory or historical Lean replay."]}
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({"status": receipt["status"], "assertions": receipt["assertions"],
                      "categories": receipt["categories"]}, indent=2))


if __name__ == "__main__":
    main()
