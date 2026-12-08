#!/usr/bin/env python3
"""Fresh exact controls after workspace recovery; not an old receipt replay."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()
META = {}
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
ALPHA, BETA = F(7159, 10000), F(36341, 50000)


def check(condition, category):
    COUNTS[category] += 1
    if not condition:
        raise AssertionError(category)


def floor_log2_q(value):
    k = value.numerator.bit_length() - value.denominator.bit_length()
    if k >= 0:
        if value.numerator < value.denominator << k:
            k -= 1
    elif value.numerator << -k < value.denominator:
        k -= 1
    return k


def mechanical(q, length):
    old = floor_log2_q(q)
    result = []
    for _ in range(length):
        q *= 3
        new = floor_log2_q(q)
        result.append(new - old)
        old = new
    return tuple(result)


def factor_controls():
    for k in range(1, 49):
        cuts = sorted(F(1 << (3**h).bit_length(), 3**h)
                      for h in range(1, k + 1))
        boundaries = [F(1)] + cuts + [F(2)]
        words = [mechanical((a+b)/2, k)
                 for a, b in zip(boundaries, boundaries[1:])]
        check(len(set(cuts)) == k, "mechanical_partition")
        check(len(set(words)) == k+1, "mechanical_partition")
        for i, cut in enumerate(cuts):
            check(mechanical(cut, k) == words[i+1], "right_cut_convention")
        for q in (F(1), F(9, 8), F(3, 2), F(31, 16)):
            check(mechanical(q, k) in words, "arbitrary_intercept")
        # Differences of two arbitrary intercept paths have only two levels.
        for left, right in ((F(1), F(31, 16)), (F(7, 4), F(9, 8)),
                            (F(11, 8), F(11, 8))):
            slack = [7]
            for a, b in zip(mechanical(left, k), mechanical(right, k)):
                slack.append(slack[-1]+a-b)
            check(max(slack)-min(slack) <= 1, "two_adjacent_slacks")
    META["complete_mechanical_dictionary_lengths"] = [1, 48]


def barriers(L, n):
    power = 3**(L+2)
    result = []
    for _ in range(n+1):
        result.append(power.bit_length()-1-L-7)
        power *= 3
    return result


def blocks(totals, u, cut, start=16):
    result = []
    a = start
    while a <= cut:
        b = a+1
        while b <= cut and totals[b] <= u[a]:
            b += 1
        c = b-1
        result.append((a, b, c-a, u[a]-totals[c]))
        a = b
    return result


def variation_controls(totals, u, cut):
    partition = blocks(totals, u, cut)
    budget = u[cut]-51-(cut-16)
    downward = sum(max(0, totals[i]-totals[i-1]-u[i]+u[i-1])
                   for i in range(17, cut+1))
    check(downward <= budget, "downward_variation")
    eligible = [(a, b, ell, undershoot)
                for a, b, ell, undershoot in partition
                if ell <= 3 and undershoot+ell <= 4]
    for a, b, ell, undershoot in eligible:
        check(u[b-1]-totals[b-1] <= 6, "eligible_terminal_depth")
    for D in (6, 7, 8, 12, 32, 64):
        count = sum(u[a]-totals[a] >= D+1 for a, _, _, _ in eligible)
        check((D-5)*count <= budget, "deep_entry_count")
    return partition


def formal_controls():
    records = []
    for L in (900, 901, 937, 1024, 2048, 3500, 4096):
        n = 17*L//8
        m = n-16
        d = 3*m//4
        q = 16+d
        u = barriers(L, n)
        totals = [0]
        for value in P:
            totals.append(totals[-1]+value)
        a = None
        for h in range(1, m):
            value = min(51+3*h, u[16+h]-1)
            totals.append(value)
            if value == u[16+h]-1:
                a = h
                break
        check(a is not None, "formal_hit")
        A = 16+a
        for i in range(A+1, n):
            totals.append(u[i-1]+1)
        totals.append(u[n])
        check(len(totals) == n+1, "formal_length")
        check(F(L, 4)-F(33, 2) < a < F(3*L, 7), "hitting_window")
        check(a < d < m-1, "formal_cut_order")
        check(n <= 3*L-2 and m >= 64 and u[n]-51-m >= 36,
              "full_auxiliary_feasibility")
        word = [totals[i]-totals[i-1] for i in range(1, n+1)]
        check(tuple(word[:16]) == P, "protected_prefix")
        check(word[A] == 2, "tail_join")
        check(word[-1] in (2, 3), "terminal_valuation")
        check(all(v == 3 for v in word[16:A-1]), "unclipped_ramp")
        check(word[A-1] in (2, 3), "hit_valuation")
        check(all(1 <= v <= 3 for v in word[16:]), "positive_future")
        slack = [u[i]-totals[i] for i in range(n+1)]
        check(min(slack) >= 0, "all_barriers")
        check(max(len(list(g)) for _, g in groupby(slack[16:])) <= 3,
              "short_constant_episodes")
        # A second calculation: cumulative mechanical word at shifted phase.
        phase_power = F(3**(L+A+2), 1 << (u[A]+L+7))
        expected = mechanical(phase_power, n-A-2)
        check(tuple(word[A+1:n-1]) == expected, "shifted_mechanical_tail")
        H_num = G_num = 0
        for i in range(17, n):
            H_num = 3*H_num + (1 << (u[i]+L+7))
            G_num = 3*G_num + (1 << (totals[i]+L+7))
        denominator = 3**(L+n+1)
        H, G = F(H_num, denominator), F(G_num, denominator)
        check(ALPHA*(m-1)-F(3, 5) <= H <= BETA*(m-1)+F(3, 5),
              "phase_sum_control")
        check(G-H/3 > F(25*L, 96)-F(9, 2), "lower_band_surplus")
        check(2*H/3-G > F(5*L, 96)-F(61, 16), "upper_band_surplus")
        gp = F(3**(L+18), 1 << (L+58))
        gn = F(3**(L+n+2), 1 << (L+7+totals[n]))
        lam = gn/gp
        A0, c0, a0 = lam/3+gn*H/3, 62*gn/3, 1+lam
        width = A0-c0-a0
        lower, upper = a0+width/3, a0+2*width/3
        offset = lam/3+gn*G/3
        check(1 < gn < 2 and gp > 24, "original_coefficients")
        check(width > 0 and lower < offset < upper, "full_real_band")
        check((3/gn)*(upper-offset) > F(5*L-4286, 96),
              "scaled_upper_band_margin")
        # Direct affine recurrence, independent of the phase-sum endpoint.
        carry = 13
        cp = None
        for i in range(n):
            carry = 3*carry + (1 << (totals[i]+7))
            if i+1 == 16:
                cp = carry
        yp = F(3**(L+18)+cp, 1 << 58)
        yn = F(3**(L+n+2)+carry, 1 << (totals[n]+7))
        check(yn-lam*yp == offset, "affine_endpoint_identity")
        check(yn > (1 << L)-1, "original_target_endpoint")
        partition = variation_controls(totals, u, q)
        anchors = {x[0]: x for x in partition}
        for i in range(A+1, q+1):
            check(anchors[i] == (i, i+1, 0, slack[i]), "one_visit_renewal")
            check(totals[i+1] > u[i], "complete_tail_crossing")
        eligible_count = sum(ell <= 3 and undershoot+ell <= 4
                             for _, _, ell, undershoot in partition)
        check(eligible_count >= d-a > F(261*L, 224)-F(55, 4),
              "linear_expensive_count")
        exposed_num = 0
        for i in range(17, q+1):
            exposed_num = 3*exposed_num + (1 << (totals[i]+L+7))
        exposed = F(exposed_num, 3**(L+q+3))
        check(exposed > F(m, 60)+F(7*L, 48)-F(361, 180),
              "linear_carry_lower_bound")
        check(108477*a < 72682*(m-1)+2950000, "score_upper_obstruction")
        v = m-a-1
        k = (12*(L+1)+18)//19
        check(v > 2*k+1, "actualness_negative_control")
        records.append({"L": L, "scope": "formal, not a nonbase actual orbit",
                        "hit_relative": a, "tail_visits": v,
                        "residence_limit": 2*k+1,
                        "expensive_blocks": eligible_count,
                        "final_block_complete": totals[q+1] > u[q]})
    META["formal_profiles"] = records


def actual_base_controls():
    L = 163
    n = 17*L//8
    u = barriers(L, n)
    z = (3**(L+2)+13)//128
    target = (1 << L)-1
    y = z
    ys, totals, word = [y], [0], []
    while y >= target:
        raw = 3*y+1
        value = (raw & -raw).bit_length()-1
        y = raw >> value
        word.append(value)
        totals.append(totals[-1]+value)
        ys.append(y)
    check(tuple(word[:16]) == P, "actual_base_prefix")
    check(len(word) == 216, "actual_base_first_odd_descent")
    for i in range(216):
        check(ys[i] >= target and totals[i] <= u[i], "actual_base_guard")
    for cut in range(16, 216):
        variation_controls(totals, u, cut)
    META["actual_base"] = {"r": 4, "L": L, "guarded_cuts": [16, 215],
                          "guarded_prefix_controls": 200,
                          "first_odd_checkpoint_below_original_target": 216,
                          "not_the_declared_full_cut": True}


def constants_and_strips():
    check(3**12 > 2**19 and 3**5 < 2**8 and 3**3 < 2**5
          and 3**2 > 2**3, "exact_power_inputs")
    check(1530000-10*108477-60000 == 385230, "score_deletion_margin")
    check(F(13, 60)*F(17, 8)-F(7, 15)*F(3, 7) == F(25, 96),
          "band_constants")
    check(F(61, 16)+F(124, 3)-F(1, 2) == F(4286, 96),
          "band_constants")
    check(F(95, 56)-F(24, 19) == F(461, 1064), "exclusion_constants")
    check((18+3+F(24, 19))*1064 == 23688, "exclusion_constants")
    check(F(3, 5)*(F(8, 17)+F(3, 4)) == F(249, 340),
          "deep_entry_constants")
    check(F(249, 160)/59 == F(249, 9440), "deep_entry_constants")
    for L in list(range(163, 194))+[900, 1024]:
        n = 17*L//8
        ceiling = 1+F(n, 3)
        for sigma in range(8):
            diameter = (1 << sigma)*(3*(1 << L)+4*ceiling)
            k = (12*(L+sigma+1)+18)//19
            check(diameter < 1 << (L+sigma+2), "combined_strip")
            check(2*3**k > diameter, "doubled_ternary_cutoff")
    for L in range(900, 1001):
        check(5*L-4286 > 0 and 461*L > 23688, "uniform_range_edges")


def main():
    factor_controls()
    constants_and_strips()
    formal_controls()
    actual_base_controls()
    paths = [HERE/"CHANGING_SLACK_MECHANICAL_TAILS.md",
             HERE/"report_fragment.tex", Path(__file__).resolve()]
    receipt = {
        "schema_version": 1, "status": "passed",
        "recovery_baseline": "e731a87a42f0c29361c10958a13299b836807c8e",
        "reconstructed_not_byte_identical": True,
        "assertions": sum(COUNTS.values()), "categories": dict(COUNTS),
        "metadata": META,
        "sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                   for p in paths},
        "scope": {"uniform_proofs": "Separate ordinary arguments in the note.",
                  "actual_source": "Only r=4; 200 guarded prefix cuts.",
                  "formal_profiles": "No source actualness asserted.",
                  "prior_lost_counts_reused": False,
                  "historical_suites_or_lean_replayed": False,
                  "source_renewal_upper_count_proved": False}}
    (HERE/"validation.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({"status": "passed", "assertions": receipt["assertions"],
                      "categories": dict(COUNTS)}, indent=2))


if __name__ == "__main__":
    main()
