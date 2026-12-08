#!/usr/bin/env python3
"""Separate forward-coordinate controls for the exact-source global theorem."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "research_directions").is_dir())
COMPONENT = HERE.parent
GLOBAL = COMPONENT / "global"
COUNTS = Counter()


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v3(value):
    if value <= 0:
        raise ValueError("positive input required")
    count = 0
    while value % 3 == 0:
        value //= 3
        count += 1
    return count


def step(value):
    return value // 2 if value % 2 == 0 else (3 * value + 1) // 2


def walk(value, length):
    states, bits = [value], ""
    for _ in range(length):
        bits += str(value % 2)
        value = step(value)
        states.append(value)
    return states, bits


def prefixes(last=35):
    """Use the normalized integer recurrence, with no author-module import."""
    u, d, word = 3, 2, "EE"
    result = {}
    for n in range(3, last + 1):
        k = n - 3
        result[n] = {"U": u, "D": d, "k": k, "word": word,
                     "e": v3(u), "r0": max(3, 2 * d - 3 * k)}
        residue = u % 3
        if residue == 0:
            u, extra = 2 * u // 3, 0
        elif residue == 1:
            u, extra = (8192 * u - 455) // 3, 12
        else:
            u, extra = (128 * u - 7) // 3, 6
        d += 1 + extra
        word += "O" + "E" * extra
    return result


PREFIX = prefixes()


def reverse_bits(inverse):
    return "".join("1" if c == "O" else "0" for c in reversed(inverse))


def forward_coefficients(bits):
    a, b = 1, 0
    for i, bit in enumerate(bits):
        if bit == "1":
            a, b = 3 * a, 3 * b + 2 ** i
    return a, b, 2 ** len(bits)


def source_from_forward(n, run, target_residue=20):
    """Solve forward affine membership, independently of the U residue formula."""
    inverse = PREFIX[n]["word"] + "O" * run
    a, b, denominator = forward_coefficients(reverse_bits(inverse))
    rhs = b + target_residue * a - 20 * denominator
    if rhs % 3 ** n:
        raise AssertionError("forward congruence not compatible with source neighborhood")
    modulus = 3 ** run
    s = (rhs // 3 ** n) * pow(denominator, -1, modulus) % modulus
    x = 20 + 3 ** n * s
    numerator = denominator * x - b
    if numerator % a:
        raise AssertionError("forward-derived target not integral")
    return x, numerator // a, inverse


def forced_test(x, n):
    if x <= 20 or (x - 20) % 3 ** n:
        return None
    p = PREFIX[n]
    h = p["U"] + 2 ** p["D"] * ((x - 20) // 3 ** n)
    b = v3(h)
    run, unit = b + 2, h // 3 ** b
    if run < p["r0"] or pow(2, run, 9) * unit % 9 != 7:
        return None
    return run, 3 * 2 ** run * unit - 1, p["word"] + "O" * run


def overlap_and_scope_controls():
    for n in (3, 4, 17, 18, 32, 33, 34, 35):
        p = PREFIX[n]
        base = 27 * p["U"] - 1
        states, bits = walk(base, p["D"])
        check(states[-1] == 20 and bits == reverse_bits(p["word"]),
              "normalized_recursion_reverses_to_actual_base_word")
        check(p["e"] <= p["r0"] - 3,
              "base_valuation_is_strictly_below_eligible_run")
    check([PREFIX[n]["e"] for n in range(32, 36)] == [3, 2, 1, 0]
          and [PREFIX[n]["r0"] for n in range(32, 36)] == [407, 406, 405, 404],
          "three_step_overlap_block_and_exact_threshold_transfer")

    records = []
    for n, run, expected_depths in ((3, 4, [3, 4]),
                                    (17, PREFIX[17]["r0"], [17, 18]),
                                    (32, PREFIX[32]["r0"], [32, 33, 34, 35])):
        x, y, inverse = source_from_forward(n, run)
        m = v3(x - 20)
        passes = [(depth, forced_test(x, depth)) for depth in range(3, m + 1)]
        passes = [(depth, result) for depth, result in passes if result is not None]
        check([depth for depth, _ in passes] == expected_depths
              and m == expected_depths[-1],
              "forward_derived_source_has_exact_passing_depths")
        check(all(result[1:] == (y, inverse) for _, result in passes),
              "all_passing_labels_reproduce_identical_complete_certificate")
        check(all(result[0] == run - (depth - n) for depth, result in passes),
              "forced_run_shifts_without_replacing_it_by_canonical_choice")
        states, bits = walk(y, len(inverse))
        check(0 < y < x and y % 27 == 20 and states[-1] == x
              and bits == reverse_bits(inverse),
              "forward_derived_certificate_is_actual_and_strict")
        records.append({"initial_label": n, "source_exact_depth": m,
                        "passing_depths": expected_depths,
                        "initial_run": run, "deepest_run": passes[-1][1][0],
                        "source_bits": x.bit_length()})
    check(forced_test(1154, 4)[0] == 3 and 4 + 23 * (4 - 3) == 27,
          "canonical_deepest_run_would_lose_known_valid_certificate")

    # This is deliberately outside the theorem's declared sufficient budget.
    n = 13
    run = PREFIX[n]["r0"] - 1
    x, y, inverse = source_from_forward(n, run)
    a, b, denominator = forward_coefficients(reverse_bits(inverse))
    check(run == 113 and PREFIX[n]["r0"] == 114
          and v3(x - 20) == n
          and all(forced_test(x, depth) is None for depth in range(3, n + 1)),
          "global_rejection_is_only_for_the_stated_eligible_budget")
    states, bits = walk(y, len(inverse))
    check(0 < y < x and y % 27 == 20 and denominator < a and b > 0
          and bits == reverse_bits(inverse) and states[-1] == x,
          "same_prefix_can_have_a_shorter_actual_certificate_outside_budget")

    run = PREFIX[n]["r0"]
    x, y, inverse = source_from_forward(n, run, target_residue=2)
    h = PREFIX[n]["U"] + 2 ** PREFIX[n]["D"] * ((x - 20) // 3 ** n)
    check(v3(x - 20) == n and v3(h) + 2 == run
          and y % 27 == 2 and y % 27 != 20
          and all(forced_test(x, depth) is None for depth in range(3, n + 1)),
          "eligible_run_still_requires_the_exact_normalized_unit")
    check(0 < y < x and walk(y, len(inverse))[0][-1] == x
          and walk(y, len(inverse))[1] == reverse_bits(inverse),
          "outside_S_ancestor_is_not_a_same_set_certificate")
    return records


def outside_neighborhood_controls():
    for x, m in ((47, 3), (20 + 3 ** 17, 17), (20 + 2 * 3 ** 17, 17)):
        for n in range(m + 1, m + 5):
            p = PREFIX[n]
            numerator = 3 ** n * p["U"] + 2 ** p["D"] * (x - 20)
            plus_one = F(numerator, 3 ** (n - 3))
            check(v3(numerator) == m
                  and v3(plus_one.numerator) - v3(plus_one.denominator) == m - n + 3,
                  "outside_neighborhood_exact_rational_prefix_valuation")
            after_three = F(8, 27) * plus_one - 1
            check(after_three.denominator > 1
                  and ((plus_one - 1).denominator == 1) == (n <= m + 3),
                  "undeclared_larger_prefix_cannot_supply_three_actual_tail_inversions")
            if n <= m + 3:
                base = int(plus_one - 1)
                states, bits = walk(base, p["D"])
                check(states[-1] == x and bits == reverse_bits(p["word"]),
                      "integer_outside_neighborhood_prefix_can_be_actual_before_tail_fails")


def exact_depth_binary_controls():
    check(PREFIX[17]["U"] == 50648833853554746743572187667
          and PREFIX[17]["U"] % 9 == 3,
          "exact_skipped_depth17_integer_witness")
    records = []
    for bits in ("001011", "111100" * 16 + "0000011"):
        a, b, binary = forward_coefficients(bits)
        binary_residue = -b * pow(a, -1, binary) % binary
        ternary = 3 ** 18
        for unit in (1, 2):
            residue = 20 + unit * 3 ** 17
            lift = (binary_residue - residue) * pow(ternary, -1, binary) % binary
            x, period = residue + ternary * lift, ternary * binary
            states, actual = walk(x, len(bits))
            check(v3(x - 20) == 17 and actual == bits
                  and x > 0 and x < period,
                  "both_exact_depth_unit_classes_meet_actual_binary_words")
            check(all(forced_test(x + period * shift, n) is None
                      for shift in (0, 3) for n in range(3, 18)),
                  "every_admissible_label_fails_on_skipped_depth_controls")
            if len(bits) > 6:
                current, slope = x, period
                coefficient_guards = True
                above_source = True
                for bit in bits:
                    coefficient_guards &= current % 2 == int(bit) and slope % 2 == 0
                    if bit == "1":
                        current, slope = (3 * current + 1) // 2, 3 * slope // 2
                    else:
                        current, slope = current // 2, slope // 2
                    above_source &= current > x and slope >= period
                old_parameter = (x - 20) // 3 ** 12
                check(coefficient_guards and above_source
                      and x % 3 ** 13 == 20
                      and (17 + 2 ** 19 * old_parameter) % 3 == 2,
                      "entire_skipped_depth_progression_retains_old_finite_prefix_scope")
                check(states[6 * 16] % 64 == 32 and states[6 * 16 + 6] % 2 == 1,
                      "old_zero_refinement_guards_still_fail")
            records.append({"word_length": len(bits), "unit_mod3": unit,
                            "source_bits": x.bit_length(),
                            "exact_depth": 17})
    return records


def finite_base_scope_controls():
    orbit, current = [], 20
    while current not in orbit:
        orbit.append(current)
        current = step(current)
    check(orbit == [20, 10, 5, 8, 4, 2, 1] and current == 2,
          "convergent_base_has_a_finite_orbit_set")
    check([x for x in range(1, 47) if x % 27 == 20] == [20]
          and 47 not in orbit,
          "single_base_cannot_supply_direct_ancestor_for47")
    x_states, x_bits = walk(128, 4)
    y_states, y_bits = walk(20, 3)
    check(x_states[-1] == y_states[-1] == 8
          and x_bits == "0000" and y_bits == "001"
          and 20 < 128 and 128 % 27 == 20 and 128 not in orbit,
          "general_two_arm_merger_is_outside_finite_base_obstruction")


def main():
    canonical = json.loads((GLOBAL / "validation.json").read_text())
    for relative, digest in canonical["sha256"].items():
        if sha256((ROOT / relative).read_bytes()).hexdigest() != digest:
            raise AssertionError("canonical input hash mismatch: " + relative)
    overlaps = overlap_and_scope_controls()
    outside_neighborhood_controls()
    skipped = exact_depth_binary_controls()
    finite_base_scope_controls()
    controls = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "forward_derived_overlap_examples": overlaps,
        "skipped_depth_binary_controls": skipped,
        "canonical_suite_replayed": False,
        "shared_discussion_counted_as_independent_author_evidence": False,
        "canonical_input_bindings_verified": len(canonical["sha256"]),
    }
    controls_path = HERE / "global_controls.json"
    controls_path.write_text(json.dumps(controls, indent=2) + "\n")
    inputs = [GLOBAL / name for name in
              ("EXACT_SOURCE_COVERAGE.md", "verify_source_coverage.py", "validation.json")]
    inputs += [COMPONENT / "arithmetic/RECURSIVE_PREFIX_FAMILIES.md",
               ROOT / "research_directions/sufficient-set-residuals-2026-12-08/dynamics/POST_EXIT_RETURN_CYLINDERS.md",
               ROOT / "research_directions/sufficient-set-mergers-2026-12-08/global/SUFFICIENT_SET_GLOBAL_BRIDGE.md"]
    inputs += [COMPONENT / name for name in ("README.md", "PROVENANCE.md", "NEXT_SOURCE_STEP.md")]
    inputs += [HERE / "GLOBAL_REVIEW.md", Path(__file__).resolve(), controls_path]
    receipt = {
        "status": "accepted_with_stated_hypotheses",
        "independent_assertions": controls["assertions"],
        "canonical_assertions_not_recounted": canonical["assertions"],
        "canonical_input_bindings_verified": len(canonical["sha256"]),
        "scope": "Final global proof and code review with separate forward-coordinate controls. Shared development discussion is not counted as independent author evidence; no external or formal replay.",
        "sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                   for p in inputs},
    }
    (HERE / "global_review.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"],
                      "independent_assertions": receipt["independent_assertions"],
                      "bindings": len(receipt["sha256"]),
                      "canonical_input_bindings_verified": len(canonical["sha256"])}))


if __name__ == "__main__":
    main()
