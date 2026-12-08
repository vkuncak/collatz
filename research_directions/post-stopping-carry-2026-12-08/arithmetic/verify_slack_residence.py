#!/usr/bin/env python3
"""Exact finite controls for constant-slack residence.

No nonbase full prescribed source is materialized. Formal ramp examples
test a rejected class, not the premise of actualness.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()
META = {}
BETA = F(36341, 50000)
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)


def check(condition, category):
    COUNTS[category] += 1
    if not condition:
        raise AssertionError(category)


def v2(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def floor_log2_q(x):
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if k >= 0:
        if x.numerator < (x.denominator << k):
            k -= 1
    elif (x.numerator << (-k)) < x.denominator:
        k -= 1
    return k


def mechanical_factor(intercept_power, length):
    """The intercept is x=log2(intercept_power), with 1<=2^x<2."""
    previous = floor_log2_q(intercept_power)
    word = []
    power = intercept_power
    for _ in range(length):
        power *= 3
        current = floor_log2_q(power)
        word.append(current - previous)
        previous = current
    return tuple(word)


def full_dictionary(length):
    powers = [3 ** h for h in range(1, length + 1)]
    cuts = sorted(F(1 << q.bit_length(), q) for q in powers)
    boundaries = [F(1)] + cuts + [F(2)]
    words = [mechanical_factor((left + right) / 2, length)
             for left, right in zip(boundaries, boundaries[1:])]
    check(len(set(cuts)) == length, "mechanical_cut_points")
    check(len(set(words)) == length + 1, "complete_factor_dictionary")
    for i, cut in enumerate(cuts):
        check(mechanical_factor(cut, length) == words[i + 1],
              "cut_endpoint_convention")
    for word in words:
        check(len(word) == length and set(word) <= {1, 2},
              "mechanical_letters")
    return set(words)


def mechanical_controls():
    dictionaries = {}
    for k in range(1, 97):
        dictionaries[k] = full_dictionary(k)
        for exponent in (1, 2, 3, 17, 53, 163, 257):
            power = 3 ** exponent
            intercept = F(power, 1 << (power.bit_length() - 1))
            word = mechanical_factor(intercept, k)
            check(word in dictionaries[k], "source_phase_membership")
            direct = tuple((3 ** (exponent + h)).bit_length()
                           - (3 ** (exponent + h - 1)).bit_length()
                           for h in range(1, k + 1))
            check(word == direct, "mechanical_floor_identity")
    META["complete_dictionary_lengths"] = [1, 96]
    return dictionaries


def actual_word(seed, length):
    y = seed
    word = []
    for _ in range(length):
        raw = 3 * y + 1
        a = v2(raw)
        word.append(a)
        y = raw >> a
    return tuple(word), y


def affine_numerator(word):
    total = numerator = 0
    for a in word:
        numerator = 3 * numerator + (1 << total)
        total += a
    return total, numerator


def divisibility_controls(dictionaries):
    records = 0
    for k in range(1, 9):
        residues = {}
        for seed in range(1, 1024, 2):
            word, endpoint = actual_word(seed, k)
            total, numerator = affine_numerator(word)
            check((1 << total) * endpoint == 3 ** k * seed + numerator,
                  "actual_affine_oracle")
            key = endpoint % (2 * 3 ** k)
            if word in residues:
                check(key == residues[word], "equal_past_divisibility")
            else:
                residues[word] = key
            records += 1
        for word in dictionaries[k]:
            total, numerator = affine_numerator(word)
            modulus = 1 << (total + 1)
            residue = ((1 << total) - numerator) * pow(3 ** k, -1, modulus) % modulus
            check(residue & 1 == 1, "complete_cylinder_oddness")
            word0, y0 = actual_word(residue, k)
            word1, y1 = actual_word(residue + modulus, k)
            check(word0 == word1 == word, "actual_cylinder_words")
            check(y1 - y0 == 2 * 3 ** k, "sharp_divisibility_spacing")
    META["small_actual_orbit_records"] = records


def k_majorant(L, level):
    return (12 * (L + level) + 18) // 19


def arithmetic_controls():
    check(3 ** 12 > 2 ** 19, "exact_power_inputs")
    check(3 ** 5 < 2 ** 8 and 3 ** 2 > 2 ** 3, "exact_power_inputs")
    check(F(26, 27) < 1, "source_initial_carry")
    for L in range(4, 1025):
        check(2 * L + 2 < 1 << L, "strip_size_input")
    for L in list(range(163, 257)) + [3500, 3501, 4096]:
        n = 17 * L // 8
        ceiling_e = 1 + F(n, 3)
        check(ceiling_e < L + 1, "carry_height")
        for level in range(9):
            k = k_majorant(L, level)
            diameter = (1 << level) * ((1 << L) + 2 * ceiling_e)
            check(diameter < (1 << (L + level + 1)), "strip_diameter")
            check(3 ** k > 1 << (L + level), "residence_cutoff")
            check(2 * 3 ** k >= diameter, "residence_cutoff")
    for L in range(115, 1025):
        check(F(35 * L, 24) - 18 > F(24 * (L + 1), 19) + 3,
              "ramp_exclusion_threshold")
        check(89 * L > 10152, "ramp_exclusion_threshold")
    check(not (89 * 114 > 10152), "ramp_exclusion_threshold")
    check(2 * F(12, 19) / 3 == F(8, 19), "carry_coefficients")
    check(F(32, 323) * BETA > F(1, 60), "carry_coefficients")
    META["level_one_coefficient"] = {
        "numerator": (F(32, 323) * BETA).numerator,
        "denominator": (F(32, 323) * BETA).denominator,
        "scope": "Leading coefficient in m; this exceeds the sufficient target."
    }


def barriers(L, n):
    power = 3 ** (L + 2)
    out = []
    for _ in range(n + 1):
        out.append(power.bit_length() - 1 - L - 7)
        power *= 3
    return out


def formal_ramp_controls():
    records = []
    for L in list(range(163, 257, 3)) + [3500, 3501, 4096]:
        n = 17 * L // 8
        m = n - 16
        u = barriers(L, n)
        total = 51
        first_hit = None
        for h in range(1, m):
            following = min(total + 3, u[16 + h] - 1)
            check(1 <= following - total <= 3, "formal_ramp_valuations")
            total = following
            if first_hit is None and total == u[16 + h] - 1:
                first_hit = h
            if first_hit is not None:
                check(total == u[16 + h] - 1, "formal_constant_tail")
        check(first_hit is not None and first_hit >= 1, "formal_tail_boundary")
        a = first_hit
        v = m - a - 1
        k = k_majorant(L, 1)
        check(v > 2 * k + 1, "formal_residence_negative_control")
        check(a < F(2 * L, 3), "formal_tail_boundary")
        check(v > F(35 * L, 24) - 18, "formal_ramp_transfer")
        check(u[16 + a + 1] - 1 > u[16], "post_stop_tail_location")
        records.append({"L": L, "boundary": a,
                        "conservative_tail_visits": v, "actual_residence_cap": 2*k+1,
                        "scope": "Formal bounded ramp; actualness is not asserted."})
    META["formal_ramp_examples"] = records


def actual_base_controls():
    L, r = 163, 4
    n = 17 * L // 8
    u = barriers(L, n)
    numerator = 3 ** (L + 2) + 13
    check(numerator % 128 == 0, "actual_base_source")
    y = numerator // 128
    totals, values, valuations = [0], [y], []
    e = [F(13 * (1 << L), 3 ** (L + 2))]
    slacks = [u[0]]
    first_failure = None
    for i in range(1, n + 1):
        raw = 3 * y + 1
        a = v2(raw)
        y = raw >> a
        valuations.append(a)
        totals.append(totals[-1] + a)
        values.append(y)
        gamma = F(3 ** (L + i + 2), 1 << (L + 7 + totals[-1]))
        e.append(F(y) / gamma - (1 << L))
        slacks.append(u[i] - totals[-1])
        if totals[-1] > u[i]:
            first_failure = i
            break
    check(tuple(valuations[:16]) == P and totals[16] == 51, "actual_base_prefix")
    check(first_failure == 216, "actual_base_guard_stop")
    last = first_failure - 1
    check(len(set(values[:last + 1])) == last + 1, "actual_base_distinctness")
    runs = []
    a = 16
    for b in range(17, last + 2):
        if b == last + 1 or slacks[b] != slacks[a]:
            runs.append((a, b - 1, slacks[a]))
            a = b
    by_level = defaultdict(list)
    for a, b, level in runs:
        v = b - a + 1
        k = k_majorant(L, level)
        check(v <= 2 * k + 1, "actual_base_residence")
        gamma_reciprocals = [F(1 << (L + 7 + totals[i]), 3 ** (L + i + 2))
                            for i in range(a, b + 1)]
        phases = [F(1 << ((3 ** (L + i + 2)).bit_length() - 1),
                    3 ** (L + i + 2)) for i in range(a, b + 1)]
        check(e[b + 1] - e[a] == sum(gamma_reciprocals, F(0)) / 3,
              "actual_base_carry_identity")
        check(e[b + 1] - e[a] == sum(phases, F(0)) / (3 * (1 << level)),
              "actual_base_fixed_level_carry")
        check(e[b + 1] - e[a] <= (BETA * v + F(3, 5)) / (3 * (1 << level)),
              "actual_base_carry_upper")
        by_level[level].append((a, b))
    for level, intervals in by_level.items():
        k = k_majorant(L, level)
        lengths = [b - a + 1 for a, b in intervals]
        check(sum(max(v - k, 0) for v in lengths) <= k + 1,
              "actual_shared_dictionary")
        check(sum(lengths) <= (len(lengths) + 1) * k + 1,
              "actual_shared_dictionary")
        growth = sum((e[b + 1] - e[a] for a, b in intervals), F(0))
        upper = (BETA * ((len(lengths) + 1) * k + 1) + F(3*len(lengths), 5))
        upper /= 3 * (1 << level)
        check(growth <= upper, "actual_shared_carry_upper")
        points = [values[i] for a, b in intervals for i in range(a, b + 1)]
        diameter = (1 << level) * ((1 << L) + 2 * (1 + F(n, 3)))
        check(max(points) - min(points) < diameter, "actual_base_strip_diameter")
    META["actual_base"] = {
        "r": r, "L": L, "last_guarded_index": last,
        "first_barrier_failure": first_failure,
        "constant_level_runs_after_p_inclusive": len(runs),
        "longest_constant_level_run": max(b-a+1 for a,b,_ in runs),
        "scope": "Actual base prefix only; no full cut or nonbase trajectory is asserted."
    }


def write_receipt():
    paths = [
        HERE / "CONSTANT_SLACK_RESIDENCE.md",
        HERE / "verify_slack_residence.py",
        HERE / "report_fragment.tex",
        ROOT / "research_directions/source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md",
        ROOT / "research_directions/source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md",
        ROOT / "research_directions/source-occupation-2026-12-08/cover/DELAYED_BOUNDED_RAMP.md",
        ROOT / "research_directions/source-carry-upper-bound-2026-12-08/precision/PRECISION_STOPPED_CARRY.md",
        ROOT / "research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md",
        ROOT / "research_directions/residual-slack-profiles/SLACK_OCCUPATION_AND_CARRY.md",
        ROOT / "research_report/sections/background_words.tex",
    ]
    receipt = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "baseline": "4a8096f4d986e6d04879616b3adec24a1005d384",
        "metadata": META,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in paths},
        "scope": [
            "Exact finite mechanical factors and divisibility controls.",
            "The only materialized prescribed source is the base r=4.",
            "Formal ramps are negative controls for omission of actualness.",
            "No new verification of the inherited logarithmic-form theorem.",
            "No full post-stopping carry upper bound or renewal count is claimed."
        ],
    }
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": receipt["assertions"],
                      "categories": receipt["categories"],
                      "actual_base": META["actual_base"],
                      "formal_ramp_count": len(META["formal_ramp_examples"])}, indent=2))


def main():
    dictionaries = mechanical_controls()
    divisibility_controls(dictionaries)
    arithmetic_controls()
    formal_ramp_controls()
    actual_base_controls()
    write_receipt()


if __name__ == "__main__":
    main()

