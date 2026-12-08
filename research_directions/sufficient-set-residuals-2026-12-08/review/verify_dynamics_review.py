#!/usr/bin/env python3
"""Independent actual-bit-lifting review of the residual forward rules."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "research_directions").is_dir())
COMPONENT = HERE.parent
DYNAMICS = COMPONENT / "dynamics"
COUNTS = Counter()


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def step(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def trajectory(x, length):
    values = [x]
    bits = ""
    for _ in range(length):
        bits += str(x & 1)
        x = step(x)
        values.append(x)
    return values, bits


def binary_lift(word):
    """Choose successive binary digits by the actual map, not an affine inverse."""
    residue = 0
    for i, bit in enumerate(word):
        value = trajectory(residue, i)[0][-1]
        if value % 2 != int(bit):
            residue += 1 << i
    if trajectory(residue, len(word))[1] != word:
        raise AssertionError("independent parity lifting")
    return residue


def cylinder(word, n):
    binary = 1 << len(word)
    residue = binary_lift(word)
    ternary = 3 ** n
    parameter = (residue - 20) * pow(ternary, -1, binary) % binary
    return 20 + ternary * parameter, ternary * binary


def fractional_affine(word):
    slope, offset = F(1), F(0)
    for bit in word:
        if bit == "1":
            slope, offset = 3 * slope / 2, (3 * offset + 1) / 2
        else:
            slope, offset = slope / 2, offset / 2
    return slope, offset


def progression_guards(word, base, period):
    states = [(base, period)]
    for bit in word:
        if base % 2 != int(bit) or period % 2:
            return None
        if bit == "1":
            base, period = (3 * base + 1) // 2, 3 * period // 2
        else:
            base, period = base // 2, period // 2
        states.append((base, period))
    return states


def v2(x):
    return (x & -x).bit_length() - 1


def scalar_controls():
    check(81 ** 53 < 68 * 2 ** 330,
          "offset_aware_52_return_integer_margin")
    check(81 ** 53 > 2 ** 336,
          "opposite_53_return_fixed_run_integer_margin")
    check(81 ** 3 > 2 ** 19 and 3 ** 60 > 2 ** 95,
          "post_exit_and_no_descent_integer_thresholds")
    for h in (1, 51, 52, 53, 104, 105):
        j = (h + 51) // 52
        power = F(81, 64) ** h
        for source in (20, 41, 1000000007):
            ratio = power + F(65, 17 * source) * (power - 1)
            check(ratio <= F(81, 68) * power - F(13, 68)
                  and ratio < 2 ** (18 * j),
                  "original_source_offset_and_ceiling_boundaries")
        check(power > 2 ** (h // 3),
              "strict_integer_word_length_boundary")
    for source in (1, 2, 19, 20, 21, 127):
        endpoint = trajectory(source, 6)[0][-1]
        check(64 * (endpoint + 1) <= 729 * (source + 1),
              "six_step_additive_small_source_bound")
        if source >= 20:
            check(endpoint < 16 * source,
                  "six_step_four_bit_margin")


def actual_exit_residues():
    records = {}
    for symbols in product("01", repeat=6):
        word = "".join(symbols)
        source, period = cylinder(word, 3)
        states, bits = trajectory(source, 6)
        residue = states[-1] % 27
        correction = [d for d in range(4, 22)
                      if 20 * pow(2, d, 27) % 27 == residue]
        check(source % 27 == 20 and bits == word and gcd(residue, 27) == 1,
              "actual_small_exit_words_give_unit_residues")
        check(len(correction) == 1,
              "unique_correction_with_four_bit_margin")
        records[word] = (residue, correction[0])
    check(records["111100"][0] == 20
          and records["000001"] == (20, 18)
          and records["000100"][1] == 4
          and records["100000"][1] == 21,
          "continuing_word_and_extreme_correction_controls")
    leading = sum((F(1, 2 ** d) for word, (_, d) in records.items()
                   if word != "111100"), F()) / 63
    check(leading == F(147557, 44040192),
          "independent_exact_count_of_stated_refinements")
    return records


def selected_long_families(records):
    examples = []
    cases = ((3, 1, "000100"), (12, 52, "100000"),
             (13, 53, "000001"), (12, 105, "111111"))
    for n, h, word in cases:
        d = records[word][1]
        k = 18 * ((h + 51) // 52) + d
        prefix = "111100" * h + word
        complete = prefix + "0" * k
        source, period = cylinder(complete, n)
        affine_states = progression_guards(complete, source, period)
        check(affine_states is not None,
              "independent_whole_progression_actual_guards")
        target, target_step = affine_states[-1]
        slope, offset = fractional_affine(complete)
        check(target == slope * source + offset
              and target_step == slope * period,
              "fractional_affine_decoder_crosscheck")
        check(source % 3 ** n == 20 and target % 27 == 20
              and target_step % 27 == 0
              and 0 < target < source and 0 < target_step < period,
              "uniform_same_set_and_original_source_descent")
        check(v2(17 * source + 65) // 6 == h,
              "noncontinuing_word_gives_exact_exit")
        check(81 ** h < 2 ** (6 * h + 6 + k)
              and 6 + k >= h // 3 + 1,
              "actual_growing_rules_respect_length_obstruction")

        base, base_period = cylinder(prefix, n)
        before = progression_guards(prefix, base, base_period)
        z, zstep = before[-1]
        lift = (source - base) // base_period
        check(source == base + lift * base_period
              and 0 <= lift < 2 ** k and period == base_period * 2 ** k,
              "full_word_selects_one_binary_source_lift")
        check(zstep == 3 ** (n + 4 * h + word.count("1"))
              and gcd(zstep, 2 ** k) == 1
              and (z + zstep * lift) % 2 ** k == 0,
              "odd_endpoint_step_proves_unique_even_refinement")
        check(all((z + zstep * ((lift + shift) % 2 ** k)) % 2 ** k
                  for shift in (-1, 1, 2)),
              "neighboring_lifts_are_not_covered_by_this_rule")
        examples.append({"N": n, "h": h, "exit_word": word,
                         "extra_even_steps": k,
                         "source_bits": source.bit_length()})
    return examples


def fixed_run_and_leftovers():
    word = "111100" * 53 + "0" * 18
    source, period = cylinder(word, 12)
    states = progression_guards(word, source, period)
    endpoint, endpoint_step = states[-1]
    check(endpoint > source and endpoint_step > period
          and endpoint % 27 == 20,
          "whole_actual_fixed_eighteen_run_family_expands")

    examples = []
    for h in (1, 14, 15, 53):
        word = "111100" * h + "0000011"
        source, period = cylinder(word, 13)
        states = progression_guards(word, source, period)
        actual, bits = trajectory(source, len(word))
        check(states is not None and bits == word
              and source % 3 ** 13 == 20
              and [base for base, _ in states] == actual,
              "actual_common_leftover_source_and_full_prefix")
        t = (source - 20) // 3 ** 12
        check(t % 3 == 0 and (17 + 2 ** 19 * t) % 3 == 2,
              "common_leftover_fails_inverse_family")
        z = actual[6 * h]
        check(v2(17 * source + 65) // 6 == h and v2(z) == 5
              and actual[6 * h + 6] % 2 == 1,
              "common_leftover_fails_both_zero_refinements")
        if h >= 15:
            check(all(base > source and step_size >= period
                      for base, step_size in states[1:]),
                  "all_progression_members_have_finite_prefix_no_descent")
        if h == 1:
            check(0 < actual[6 * h + 6] < source
                  and actual[6 * h + 6] % 27 == 20,
                  "rule_exclusion_does_not_imply_absence_of_descent")
        if h == 14:
            check(actual[6 * h + 5] < source,
                  "no_descent_threshold_is_not_extended_below_fifteen")
        examples.append({"h": h, "source": source,
                         "minimum_prefix_state": min(actual[1:]),
                         "through_time": len(word)})
    return examples


def main():
    canonical = json.loads((DYNAMICS / "validation.json").read_text())
    canonical_bindings = 0
    for relative, digest in canonical["sha256"].items():
        if sha256((ROOT / relative).read_bytes()).hexdigest() != digest:
            raise AssertionError("canonical input hash mismatch: " + relative)
        canonical_bindings += 1
    scalar_controls()
    records = actual_exit_residues()
    examples = selected_long_families(records)
    leftovers = fixed_run_and_leftovers()
    controls = {"status": "passed", "assertions": sum(COUNTS.values()),
                "categories": dict(sorted(COUNTS.items())),
                "selected_long_word_families": examples,
                "common_leftover_examples": leftovers,
                "canonical_suite_replayed": False,
                "canonical_input_bindings_verified": canonical_bindings}
    controls_path = HERE / "dynamics_controls.json"
    controls_path.write_text(json.dumps(controls, indent=2) + "\n")
    inputs = [DYNAMICS / name for name in
              ("POST_EXIT_RETURN_CYLINDERS.md", "verify_post_exit_returns.py",
               "report_fragment.tex", "validation.json")]
    inputs += [COMPONENT / "arithmetic/RESIDUAL_INVERSE_FAMILY.md",
               ROOT / "research_directions/sufficient-set-mergers-2026-12-08/expanding/EXPANDING_RETURN_CYLINDERS.md",
               HERE / "DYNAMICS_REVIEW.md", Path(__file__).resolve(), controls_path]
    receipt = {
        "status": "accepted_with_stated_hypotheses",
        "independent_assertions": controls["assertions"],
        "canonical_assertions_not_recounted": canonical["assertions"],
        "canonical_input_bindings_verified": canonical_bindings,
        "scope": "Ordinary proof and code review with independent actual-bit-lifting controls; no universal coverage claim or historical/formal replay.",
        "sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                   for p in inputs},
    }
    (HERE / "dynamics_review.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"],
                      "independent_assertions": receipt["independent_assertions"],
                      "bindings": len(receipt["sha256"]),
                      "canonical_input_bindings_verified": canonical_bindings}))


if __name__ == "__main__":
    main()
