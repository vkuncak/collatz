#!/usr/bin/env python3
"""Targeted exact controls; does not prove imported or uniform source bounds."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
CATEGORIES = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    CATEGORIES[category] += 1


def v2(value):
    assert value != 0
    return (abs(value) & -abs(value)).bit_length() - 1


def compositions(total):
    if total == 0:
        yield ()
    else:
        for first in range(1, total + 1):
            for rest in compositions(total - first):
                yield (first,) + rest


def ordered(word):
    total = 0
    numerator = 0
    for valuation in word:
        numerator = 3 * numerator + (1 << total)
        total += valuation
    return total, numerator


def residue(word):
    total, numerator = ordered(word)
    modulus = 1 << (total + 1)
    return ((1 << total) - numerator) * pow(3 ** len(word), -1, modulus) % modulus


def actual_word(source, word, category):
    states = [source]
    for valuation in word:
        numerator = 3 * states[-1] + 1
        check(v2(numerator) == valuation, category)
        states.append(numerator >> valuation)
        check(states[-1] > 0 and states[-1] % 2 == 1, category)
    return states


@lru_cache(maxsize=None)
def source_mod(parameter, bits):
    """Exact z_j modulo 2^bits, without constructing L_j or z_j."""
    r = 4 + (1 << 54) * parameter
    # ord_(2^(bits+7))(3)=2^(bits+5); L+2=2*3^r+3.
    exponent = (2 * pow(3, r, 1 << (bits + 4)) + 3) % (1 << (bits + 5))
    numerator = (pow(3, exponent, 1 << (bits + 7)) + 13) % (1 << (bits + 7))
    assert numerator % 128 == 0
    return numerator // 128


def inverse_parameter(word):
    total, _ = ordered(word)
    precision = total - 51
    target = residue(word)
    parameter = 0
    for bit in range(precision):
        bits = 53 + bit
        candidates = (parameter, parameter + (1 << bit))
        matches = [candidate for candidate in candidates
                   if source_mod(candidate, bits) == target % (1 << bits)]
        check(len(matches) == 1, "inverse_source_lifting")
        parameter = matches[0]
    check(source_mod(parameter, total + 1) == target, "inverse_source_lifting")
    return parameter


def source_controls():
    base = (3 ** 165 + 13) // 128
    for bits in range(1, 81):
        check(source_mod(0, bits) == base % (1 << bits), "modular_source")
    for bits in range(1, 9):
        modulus = 1 << (52 + bits)
        base_mod = source_mod(0, 52 + bits)
        values = []
        for parameter in range(1 << bits):
            difference = (source_mod(parameter, 52 + bits) - base_mod) % modulus
            check(difference % (1 << 52) == 0, "source_isometry_permutations")
            values.append(difference >> 52)
        check(sorted(values) == list(range(1 << bits)), "source_isometry_permutations")
    residues = [source_mod(j, 60) for j in range(128)]
    for j in range(128):
        for k in range(j):
            check(v2(residues[j] - residues[k]) == 52 + v2(j - k),
                  "source_isometry_pairs")
    word_count = 0
    for total in range(0, 8):
        for suffix in compositions(total):
            word = P + suffix
            parameter = inverse_parameter(word)
            check(0 <= parameter < (1 << total), "inverse_source_lifting")
            actual_word(residue(word), word, "complete_source_cylinders")
            word_count += 1
    DETAILS["inverted_suffix_words"] = word_count


def cylinder_and_cofactor_controls():
    words = 0
    for total in range(1, 10):
        for word in compositions(total):
            source = residue(word)
            first = actual_word(source, word, "positive_word_cylinders")
            second = actual_word(source + (1 << (total + 1)), word,
                                 "positive_word_cylinders")
            check((second[0] - first[0]) % (1 << (total + 1)) == 0,
                  "equal_word_divisibility")
            check((second[-1] - first[-1]) % (3 ** len(word)) == 0,
                  "equal_word_divisibility")
            check(second[-1] - first[-1] == 2 * 3 ** len(word),
                  "equal_word_divisibility")
            cumulative = 0
            cofactor = 13
            for index, valuation in enumerate(word):
                cofactor = 3 * cofactor + (1 << (cumulative + 7))
                cumulative += valuation
                # Independent ordered-sum definition, not recurrence.
                offset = sum(3 ** (index - h) * 2 ** sum(word[:h])
                             for h in range(index + 1))
                check(cofactor == 13 * 3 ** (index + 1) + 128 * offset,
                      "cofactor_ordered_identity")
                check(cofactor > 0 and cofactor % 2 == 1 and cofactor % 3 != 0,
                      "cofactor_arithmetic")
            words += 1
    DETAILS["positive_words"] = words


def barriers(length):
    n = 17 * length // 8
    power = 3 ** (length + 2)
    result = []
    for _ in range(n + 1):
        result.append(power.bit_length() - 1 - length - 7)
        power *= 3
    return result


def omega(slack):
    return (15, 7, 3, 1)[slack] if slack < 4 else 0


def ramp_control(length):
    limits = barriers(length)
    n = len(limits) - 1
    m = n - 16
    cut = 16 + 3 * m // 4
    sums = [0]
    for valuation in P:
        sums.append(sums[-1] + valuation)
    for index in range(17, n):
        sums.append(min(sums[-1] + 3, limits[index] - 1))
    sums.append(limits[n])
    entry = next(i for i in range(17, n) if limits[i] - sums[i] == 1)
    check(entry - 16 < Fraction(2 * length, 3), "ramp_entry")
    check(all(sums[i] - sums[i - 1] == 3 for i in range(17, entry)), "ramp_entry")
    check(all(1 <= sums[i] - sums[i - 1] <= 3 for i in range(17, n + 1)),
          "bounded_ramp")
    power = 3 ** (length + 2)
    cofactor = 13
    snapshots = {}
    floor_carry = []
    direct_state = Fraction(power + 13, 128) if length <= 165 else None
    for index in range(n + 1):
        slack = limits[index] - sums[index]
        check(slack >= 0, "ramp_guards")
        gamma_den = 1 << (length + 7 + sums[index])
        check(power > gamma_den, "ramp_guards")
        carry_num = cofactor << length
        floor_carry.append(3 * carry_num // power)
        if index in (16, 17, entry, cut + 1):
            snapshots[index] = (carry_num, power)
        phase_num = 1 << (power.bit_length() - 1)
        check(phase_num * omega(slack) == max(16 * gamma_den - phase_num, 0),
              "weighted_carry_identity")
        if direct_state is not None:
            check(direct_state == Fraction(power + cofactor, 1 << (sums[index] + 7)),
                  "independent_real_affine_replay")
        if index < n:
            cofactor = 3 * cofactor + (1 << (sums[index] + 7))
            if direct_state is not None:
                direct_state = (3 * direct_state + 1) / (1 << (sums[index + 1] - sums[index]))
            power *= 3
    check(all(value in (0, 1) for value in
              (floor_carry[i + 1] - floor_carry[i] for i in range(n))),
          "normalized_carry_levels")
    entry_num, entry_den = snapshots[entry]
    end_num, end_den = snapshots[cut + 1]
    check(entry_num * 32 > entry_den and entry_num < 7 * entry_den, "compact_entry_carry")
    span = cut - entry + 1
    difference_num = end_num - entry_num * 3 ** span
    check(12 * difference_num > span * end_den, "linear_tail_growth")
    check(6 * difference_num < span * end_den, "linear_tail_growth")
    check(floor_carry[cut + 1] - floor_carry[entry] >= span // 4,
          "normalized_carry_levels")
    check(sum(omega(limits[i] - sums[i]) for i in range(entry, cut + 1)) == 7 * span,
          "tail_weight")
    if length >= 3500:
        check(span > Fraction(89 * length, 96) - 14, "linear_tail_length")
    return {"L": length, "entry": entry, "cut": cut, "tail_visits": span,
            "normalized_level_crossings": floor_carry[cut + 1] - floor_carry[entry],
            "all_exposed_weight": sum(omega(limits[i] - sums[i]) for i in range(17, cut + 1)),
            "scope": "formal algebra control; not a nonbase actual source trajectory"}


def base_actual_control():
    length = 163
    target = (1 << length) - 1
    limits = barriers(length)
    n = len(limits) - 1
    y = (3 ** (length + 2) + 13) // 128
    states = [y]
    sums = [0]
    word = []
    carry = 13
    first_bad = None
    for i in range(1, n + 1):
        numerator = 3 * y + 1
        valuation = v2(numerator)
        carry = 3 * carry + (1 << (sums[-1] + 7))
        y = numerator >> valuation
        sums.append(sums[-1] + valuation)
        states.append(y)
        word.append(valuation)
        exact = 3 ** (length + i + 2) + carry
        check(exact == y << (sums[-1] + 7), "base_actual_cofactor")
        check(v2(exact) == sums[-1] + 7, "base_terminal_oddness")
        if first_bad is None and sums[-1] > limits[i]:
            first_bad = i
    check(tuple(word[:16]) == P, "base_actual_prefix")
    check(first_bad == 216, "base_actual_prefix")
    selected = [i for i in range(17, first_bad) if limits[i] - sums[i] <= 3]
    check(selected == [209, 210, 211, 213, 214, 215], "base_shallow_windows")
    k_minus = 0
    power = 1
    while power < 16 * target:
        power *= 3
        k_minus += 1
    past_words = []
    for i in selected:
        check(target <= states[i] < 17 * target, "base_shallow_windows")
        check(i >= 16 + k_minus, "base_shallow_windows")
        past_words.append(tuple(word[i - k_minus:i]))
    check(len(set(past_words)) == len(selected), "base_shallow_windows")
    DETAILS["base_actual"] = {"r": 4, "L": 163, "first_failed_barrier": first_bad,
                              "selected_before_failure": selected,
                              "past_window_length": k_minus,
                              "scope": "no full guarded survivor asserted"}


def arithmetic_controls():
    alpha = Fraction(7159, 10000)
    beta = Fraction(36341, 50000)
    check(alpha / 4 - beta / 6 == Fraction(34703, 600000), "threshold_constants")
    check(Fraction(34703, 600000) + Fraction(304, 15) == Fraction(12194703, 600000),
          "threshold_constants")
    check(Fraction(34703, 1800000) - Fraction(1, 60) == Fraction(4703, 1800000),
          "threshold_constants")
    check(4703 * 2593 - 12194703 == 176, "threshold_constants")
    check(4703 * 2592 - 12194703 < 0, "threshold_constants")
    check(Fraction(233093, 600000) - Fraction(3, 8) == Fraction(8093, 600000),
          "threshold_constants")
    check(Fraction(61, 9) + Fraction(2, 15) == Fraction(311, 45) < 7,
          "threshold_constants")
    check((1 << 49) > 163, "source_precision_height")
    for length in range(163, 1025):
        target = (1 << length) - 1
        power = 1
        k_minus = 0
        while power < 16 * target:
            power *= 3
            k_minus += 1
        n = 17 * length // 8
        check(16 + k_minus - 1 + length + 3 <= n, "long_window_fitting")
        check(power >= 16 * target and power // 3 < 16 * target, "long_window_fitting")
        check(1 << (length + 4) > 16 * target, "long_window_fitting")
        if length % 2 == 1:
            check(1 << ((length - 65) // 2) > length, "source_precision_height")


def main():
    arithmetic_controls()
    source_controls()
    cylinder_and_cofactor_controls()
    DETAILS["ramp_controls"] = [ramp_control(length) for length in
                                (163, 164, 165, 512, 1024, 3500, 3501, 4096, 8192)]
    base_actual_control()
    paths = [HERE / name for name in (
        "CHAT_PROVENANCE.md", "CARRY_TELESCOPING_AND_OBSTRUCTIONS.md",
        "SOURCE_PRECISION_AND_LONG_WINDOWS.md", "verify_occupation.py", "report_fragment.tex")]
    paths += [ROOT / path for path in (
        "research_directions/source-occupation-2026-12-08/cover/DELAYED_BOUNDED_RAMP.md",
        "research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md",
        "research_directions/source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md",
        "research_directions/source-contract-tests-2026-12-08/FINITE_DECODER_OBSTRUCTION.md")]
    hashes = {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in paths}
    result = {"status": "passed", "assertions": sum(CATEGORIES.values()),
              "categories": dict(sorted(CATEGORIES.items())), "sha256": hashes,
              "details": DETAILS,
              "limitations": ["No nonbase full actual trajectory was materialized.",
                              "Finite checks do not prove the proposed occupation upper bounds.",
                              "No imported approximation theorem, Lean proof, or historical suite was replayed."]}
    (HERE / "validation.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "assertions": result["assertions"],
                      "categories": result["categories"]}, sort_keys=True))


if __name__ == "__main__":
    main()
