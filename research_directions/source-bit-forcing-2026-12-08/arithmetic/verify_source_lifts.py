#!/usr/bin/env python3
"""Fresh exact controls of source curvature; never builds a nonbase source."""

from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import comb
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()
DETAILS = {}
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
D55 = 23644743928389883
D14 = 8443


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if value == 0:
        raise ValueError("v2 is used only for nonzero integers")
    value = abs(value)
    return (value & -value).bit_length() - 1


@lru_cache(maxsize=None)
def source_mod(j, bits):
    """Exact z_j mod 2^bits via two bounded modular exponentiations."""
    if j < 0 or bits < 1:
        raise ValueError("ordinary nonnegative parameter, positive precision required")
    r = 4 + (1 << 54) * j
    exponent = (2 * pow(3, r, 1 << (bits + 4)) + 3) % (1 << (bits + 5))
    numerator = (pow(3, exponent, 1 << (bits + 7)) + 13) % (1 << (bits + 7))
    if numerator % 128:
        raise AssertionError("source numerator must be divisible by 128")
    return numerator // 128


@lru_cache(maxsize=None)
def source_f(j, bits):
    """F(j) modulo 2^bits, retaining the 52 bits needed for division."""
    modulus = 1 << (bits + 52)
    difference = (source_mod(j, bits + 52) - source_mod(0, bits + 52)) % modulus
    if difference % (1 << 52):
        raise AssertionError("source isometry normalization")
    return difference >> 52


def source_h(j, depth, v, bits):
    modulus = 1 << (depth + bits)
    difference = (source_f(j + (1 << depth) * v, depth + bits)
                  - source_f(j, depth + bits)) % modulus
    if difference % (1 << depth):
        raise AssertionError("cylinder normalization")
    return difference >> depth


def inverse_bitwise(target, bits):
    """Independent inherited one-bit inverse: no affine source theorem used."""
    j = 0
    for depth in range(bits):
        modulus = 1 << (depth + 1)
        if source_f(j, depth + 1) != target % modulus:
            j += 1 << depth
        if source_f(j, depth + 1) != target % modulus:
            raise AssertionError("bitwise inverse must lift at exactly one branch")
    return j


def inverse_doubling(target, bits):
    j = depth = 0
    history = []
    while depth < bits:
        step = min(bits - depth, depth + 56)
        modulus = 1 << (depth + step)
        residual = (target - source_f(j, depth + step)) % modulus
        if residual % (1 << depth):
            raise AssertionError("inverse starting congruence")
        residual >>= depth
        slope = source_h(j, depth, 1, step)
        lift = (pow(slope, -1, 1 << step) * residual) % (1 << step)
        history.append((depth, step, lift))
        j += (1 << depth) * lift
        depth += step
    return j, history


def word_data(word):
    total = numerator = 0
    for valuation in word:
        numerator = 3 * numerator + (1 << total)
        total += valuation
    return len(word), total, numerator


def word_holds(start, word):
    """Direct modular odd-step divisions, independent of ordered numerator."""
    remaining = sum(word)
    value = start % (1 << (remaining + 1))
    if value % 2 != 1:
        return False
    for valuation in word:
        numerator = (3 * value + 1) % (1 << (remaining + 1))
        if not numerator or v2(numerator) != valuation:
            return False
        value = numerator >> valuation
        remaining -= valuation
    return value % 2 == 1


def checkpoint_mod(j, prefix, bits):
    length, total, numerator = word_data(prefix)
    modulus = 1 << (total + bits)
    value = (pow(3, length, modulus) * source_mod(j, total + bits) + numerator) % modulus
    if value % (1 << total):
        raise AssertionError("fixed incoming word must remain integral")
    return value >> total


def compositions(total, length):
    if length == 0:
        if total == 0:
            yield ()
    elif length == 1:
        if total >= 1:
            yield (total,)
    else:
        for first in range(1, total - length + 2):
            for tail in compositions(total - first, length - 1):
                yield (first,) + tail


def elementary_controls():
    for u in range(2, 130, 2):
        for n in range(2, 65):
            remainder = (1 + u) ** n - 1 - n * u
            check(v2(remainder) == 2 * v2(u) + v2(comb(n, 2)),
                  "direct_integer_binomial_remainder")
    for s in range(2, 13):
        q = 1 << s
        for v in range(2, 65):
            x = ((1 + q) ** v - 1) // q
            check(v2(x - v) == s + v2(comb(v, 2)), "geometric_remainder")
            check(v2(x) == v2(v) and v2(x - 1) == v2(v - 1),
                  "geometric_quotient_factors")
    for k in range(3, 257):
        check(v2(k * (k - 1)) <= k - 2, "higher_binomial_term_gap")


def source_curvature_controls():
    check(source_f(1, 55) == D55 and D55 % (1 << 14) == D14,
          "universal_slope_constant")
    parameters = (0, 1, 2, 3, 17, 100, (1 << 31) + 7)
    depths = (0, 1, 2, 7, 31, 55, 56, 127, 256)
    arguments = (2, 3, 4, 5, 7, 8, 9, 16, 31, 32, 65, 257)
    for j in parameters:
        for depth in depths:
            check(source_h(j, depth, 1, 55) == D55, "uniform_source_slope_55_bits")
            check(source_h(j, depth, 1, 56) == source_h(0, depth, 1, 56),
                  "fixed_depth_source_slope_56_bits")
            for v in arguments:
                expected = depth + 56 + v2(comb(v, 2))
                bits = expected + 1
                difference = (source_h(j, depth, v, bits)
                              - v * source_h(j, depth, 1, bits)) % (1 << bits)
                check(difference == 1 << expected, "exact_source_curvature_next_bit")
            bits = depth + 57
            failure = (source_h(j, depth, 2, bits)
                       - 2 * source_h(j, depth, 1, bits)) % (1 << bits)
            check(failure != 0, "affine_precision_cannot_increase_negative_control")
    for depth in depths:
        bits = depth + 56
        difference = (source_h(0, depth + 1, 1, bits)
                      - source_h(0, depth, 1, bits)) % (1 << bits)
        check(difference == 1 << (depth + 55), "exact_slope_depth_increment")
    DETAILS["curvature_grid"] = {
        "ordinary_parameters": list(parameters), "cylinder_depths": list(depths),
        "arguments": list(arguments), "measurement": "valuation plus one bit",
        "nonbase_full_sources_materialized": 0,
    }
    DETAILS["d_star_mod_2_55"] = D55
    DETAILS["d_star_mod_2_14"] = D14


def inverse_controls():
    cases = [(bits, target) for bits in range(1, 8) for target in range(1 << bits)]
    for bits in (14, 55, 56, 57, 111, 112, 167, 168, 169, 391, 392, 393, 1000):
        alternating = sum(1 << k for k in range(0, bits, 2))
        cases.extend((bits, target) for target in
                     (0, 1, (1 << bits) - 1, (1 << (bits - 1)), alternating))
    stage_examples = []
    for bits, target in cases:
        result, stages = inverse_doubling(target, bits)
        check(0 <= result < 1 << bits and source_f(result, bits) == target,
              "doubling_inverse_roundtrip")
        check(result == inverse_bitwise(target, bits), "independent_bitwise_inverse_agreement")
        check(bits <= 56 * ((1 << len(stages)) - 1)
              and (len(stages) == 1 or bits > 56 * ((1 << (len(stages) - 1)) - 1)),
              "inverse_stage_bound_exact")
        for depth, step, lift in stages:
            check(step <= depth + 56 and 0 <= lift < 1 << step,
                  "inverse_stage_affine_domain")
        if target == (1 << bits) - 1 and bits >= 55:
            stage_examples.append({"bits": bits, "steps": [step for _, step, _ in stages]})
    DETAILS["inverse_cases"] = len(cases)
    DETAILS["inverse_stage_examples"] = stage_examples


def base_and_word_controls():
    base = (3 ** 165 + 13) // 128
    for bits in (1, 14, 51, 52, 53, 107, 128, 256, 512, 1000):
        check(source_mod(0, bits) == base % (1 << bits), "modular_source_vs_actual_base")
    ys, word, totals = [base], [], [0]
    for _ in range(215):
        numerator = 3 * ys[-1] + 1
        valuation = v2(numerator)
        ys.append(numerator >> valuation)
        word.append(valuation)
        totals.append(totals[-1] + valuation)
    check(tuple(word[:16]) == P and totals[16] == 51, "actual_base_certified_prefix")
    check(all(ys[i] >= (1 << 163) - 1 for i in range(16, 216)),
          "actual_base_guarded_cut_215")
    for anchor in (16, 207, 209, 212, 214):
        prefix = tuple(word[:anchor])
        depth = totals[anchor] - 51
        check(checkpoint_mod(0, prefix, 65) == ys[anchor] % (1 << 65),
              "checkpoint_mod_vs_actual_base")
        for v in (2, 3, 8, 17):
            expected = depth + 56 + v2(comb(v, 2))
            bits = expected + 1
            modulus = 1 << (bits + 1)
            checkpoint_difference = (checkpoint_mod((1 << depth) * v, prefix, bits + 1)
                                     - ys[anchor]) % modulus
            check(checkpoint_difference % 2 == 0, "actual_prefix_checkpoint_even_difference")
            h = checkpoint_difference // 2
            check(h == (pow(3, anchor, 1 << bits) * source_h(0, depth, v, bits)) % (1 << bits),
                  "whole_incoming_prefix_transport")
            slope = (pow(3, anchor, 1 << bits) * source_h(0, depth, 1, bits)) % (1 << bits)
            check((h - v * slope) % (1 << bits) == 1 << expected,
                  "checkpoint_exact_curvature")
        length, total, numerator = word_data(prefix)
        residue = ((1 << total) - numerator) * pow(3 ** length, -1, 1 << (total + 1))
        residue %= 1 << (total + 1)
        c = (residue - source_mod(0, total + 1)) % (1 << (total + 1))
        check(c % (1 << 52) == 0 and inverse_doubling(c >> 52, depth)[0] == 0,
              "actual_complete_prefix_inverse_zero")

    internal = [item for length in range(4) for total in range(8)
                for item in compositions(total, length)]
    complete = [item + (crossing,) for item in internal for crossing in range(1, 8)]
    check(len(internal) == 64 and len(complete) == 448, "bounded_complete_word_envelope")
    anchor = 207
    prefix = tuple(word[:anchor])
    depth = totals[anchor] - 51
    zero_words = []
    for following in complete:
        length, total, numerator = word_data(following)
        check(1 <= total <= 14, "bounded_complete_word_total")
        residue_numerator = (1 << total) - numerator - 3 ** length * ys[anchor]
        check(residue_numerator % 2 == 0, "terminal_odd_inverse_integrality")
        multiplier = pow(D14 * 3 ** (anchor + length), -1, 1 << total)
        lift = multiplier * (residue_numerator // 2) % (1 << total)
        parameter = (1 << depth) * lift
        checkpoint = checkpoint_mod(parameter, prefix, total + 1)
        check(word_holds(checkpoint, following), "short_inverse_independent_odd_step_word")
        check((3 ** length * checkpoint + numerator - (1 << total)) % (1 << (total + 1)) == 0,
              "short_inverse_full_terminal_odd_congruence")
        check((lift == 0) == word_holds(ys[anchor], following),
              "zero_lift_is_exact_existing_word_condition")
        if lift == 0:
            zero_words.append(list(following))

    consecutive = []
    for start, stop, expected_word, expected_depths in (
        (207, 209, (2, 3), (364, 369)),
        (209, 212, (1, 1, 1), (369, 372)),
        (212, 214, (4, 2), (372, 378)),
    ):
        following = tuple(word[start:stop])
        length, total, numerator = word_data(following)
        residue_numerator = (1 << total) - numerator - 3 ** length * ys[start]
        lift = (pow(D14 * 3 ** (start + length), -1, 1 << total)
                * (residue_numerator // 2)) % (1 << total)
        check(following == expected_word and (totals[start] - 51, totals[stop] - 51) == expected_depths,
              "actual_base_consecutive_refinement_data")
        check(lift == 0 and word_holds(ys[start], following), "local_bit_forcing_negative_control")
        consecutive.append({"anchors": [start, stop], "word": list(following),
                            "inverse_depths": list(expected_depths), "lift": lift})
    DETAILS["complete_vocabulary_control"] = {
        "incoming_actual_base_anchor": anchor,
        "candidate_word_count": len(complete),
        "zero_refinement_words": zero_words,
        "scope": "Exact finite source-cylinder realizations; no new-parameter moving guards or shallow states asserted.",
    }
    DETAILS["actual_base_consecutive_zero_refinements"] = consecutive
    DETAILS["actual_base_scope"] = "Only j=0 source is materialized, guarded through 215; not the full declared q."


def receipt():
    sources = (
        HERE / "SOURCE_CURVATURE_AND_EXACT_LIFTS.md",
        HERE / "verify_source_lifts.py",
        HERE / "report_fragment.tex",
        HERE.parent / "dynamics/FIRST_BLOCK_VARIATION_CREDIT.md",
        ROOT / "research_directions/source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md",
        ROOT / "research_directions/bounded-entry-carry-2026-12-08/NEXT_SOURCE_TARGET.md",
        ROOT / "research_directions/bounded-entry-carry-2026-12-08/arithmetic/WEIGHTED_DEEP_ENTRY_AND_BOUNDED_VOCABULARY.md",
    )
    return {
        "status": "passed",
        "date": "2026-12-08",
        "parent_research": "ce24e17e00c842717728ec060a246727d5655d84",
        "parent_report": "6dd2c79f97bd6cc985b8e41a6120b04640120529",
        "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in sources},
        "scope": [
            "Uniform source curvature and slope statements have ordinary proofs separate from finite checks.",
            "Nonbase sources are evaluated only at bounded modular precisions; no full nonbase source or trajectory is constructed.",
            "Independent bitwise inversion checks the new doubling algorithm.",
            "Direct modular odd-step divisions check the proposed short-word inverse.",
            "Full-word cylinder realizations do not imply moving shallow-state or guard realizations.",
            "No source charge upper bound, nonbase first-overweight bit forcing or universal Collatz proof is claimed.",
            "No historical suite, Lean replay, random sampling or external peer review.",
        ],
    }


def main():
    elementary_controls()
    source_curvature_controls()
    inverse_controls()
    base_and_word_controls()
    result = receipt()
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "assertions": result["assertions"],
                      "categories": result["categories"], "sha256": result["sha256"]}, indent=2))


if __name__ == "__main__":
    main()
