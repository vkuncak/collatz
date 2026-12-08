#!/usr/bin/env python3
"""Exact controls for residual inverse families; no coverage claim."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "research_directions").is_dir())
COUNTS = Counter()
PREFIX = "OEOOOEEEOEOEOOEEEOE"
BASE_STATES = (20, 13, 26, 17, 11, 7, 14, 28, 56, 37,
               74, 49, 98, 65, 43, 86, 172, 344, 229, 458)


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def valuation(n, prime):
    if n <= 0:
        raise ValueError("positive input required")
    v = 0
    while n % prime == 0:
        n //= prime
        v += 1
    return v


def affine(word):
    a, b = F(1), F(0)
    for letter in word:
        if letter == "E":
            a, b = 2 * a, 2 * b
        else:
            a, b = 2 * a / 3, (2 * b - 1) / 3
    return a, b


def inverse_rational(z, word):
    states = [F(z)]
    for letter in word:
        z = 2 * F(z) if letter == "E" else (2 * F(z) - 1) / 3
        states.append(z)
    return states


def inverse_progression(base, step, word):
    """Coefficientwise guards for every nonnegative progression parameter."""
    for letter in word:
        if letter == "E":
            base, step = 2 * base, 2 * step
        else:
            if base % 3 != 2 or step % 3 != 0:
                raise AssertionError("inverse progression guard")
            base, step = (2 * base - 1) // 3, 2 * step // 3
        if base <= 0 or step <= 0:
            raise AssertionError("inverse progression positivity")
    return base, step


def walk(z, length):
    bits = []
    for _ in range(length):
        bits.append(str(z % 2))
        z = z // 2 if z % 2 == 0 else (3 * z + 1) // 2
    return z, "".join(bits)


def forward_bits(inverse_word):
    return "".join("0" if c == "E" else "1"
                   for c in reversed(inverse_word))


def parameter_class(r):
    modulus = 3 ** r
    residue = ((7 * 3 ** (r - 2) * pow(2, -r, modulus) - 17)
               * pow(2, -19, modulus)) % modulus
    return residue, modulus


def crt(a, m, b, n):
    return (a + m * ((b - a) * pow(m, -1, n) % n)) % (m * n)


def family_parameters(r):
    t, _ = parameter_class(r)
    w = (17 + 2 ** 19 * t) // 3 ** (r - 2)
    x = 20 + 3 ** 12 * t
    y = 3 * 2 ** r * w - 1
    return t, w, x, y


def integrity_and_depth_controls():
    words = ["".join(w) for length in range(9)
             for w in product("EO", repeat=length)]
    words += ["E" * 18, "E" * 36, "O" + "E" * 17,
              PREFIX + "E" * 16]
    member_cases = 0
    for word in words:
        states = inverse_rational(20, word)
        final_integral = states[-1].denominator == 1
        check(final_integral == all(z.denominator == 1 for z in states),
              "final_integrality_and_all_inverse_guards")
        if final_integral:
            check(all(z > 0 for z in states),
                  "integral_inverse_paths_stay_positive")
        if final_integral and states[-1].numerator % 27 == 20:
            member_cases += 1
            k = word.count("O")
            n = k + 3
            a, b = affine(word)
            check(a >= 1 and b <= 0 and states[-1] >= 20,
                  "base_member_forces_noncontracting_slope")
            for t in (1, 7):
                x = 20 + 3 ** n * t
                values = inverse_rational(x, word)
                y = values[-1]
                check(y.denominator == 1 and y.numerator % 27 == 20
                      and y >= x and y == a * x + b,
                      "odd_depth_boundary_on_unbounded_progressions")
    check(member_cases >= 5, "nontrivial_member_depth_controls_present")
    for n in (3, 4, 12, 20):
        for v in (1, 3, 17):
            x, y = 20 + 256 * 3 ** n * v, 20 + 192 * 3 ** n * v
            tx, px = walk(x, 8)
            ty, py = walk(y, 6)
            check(tx == ty == 1 + 9 * 3 ** n * v
                  and px == "00100010" and py == "001000",
                  "two_arm_scope_countercontrol_exact_words")
            check(0 < y < x and x % 27 == y % 27 == 20
                  and x % 3 ** n == 20 and x % 64 == 20,
                  "two_arm_scope_countercontrol_membership_and_size")


def prefix_controls():
    a, b = affine(PREFIX)
    check(len(PREFIX) == 19 and PREFIX.count("O") == 9
          and (a, b) == (F(2 ** 19, 3 ** 9), F(-1470946, 3 ** 9)),
          "prefix_affine_identity")
    check(inverse_rational(20, PREFIX) == list(BASE_STATES),
          "prefix_complete_base_path")
    check(20 * 2 ** 19 - 1470946 == 458 * 3 ** 9
          and 20 * 2 ** 19 - 1451263 == 17 * 3 ** 12,
          "prefix_exact_constants")
    check(inverse_progression(20, 3 ** 12, PREFIX)
          == (458, 27 * 2 ** 19),
          "prefix_uniform_coefficientwise_guards")
    for t in (0, 1, 14234, 10 ** 6):
        x = 20 + 3 ** 12 * t
        states = inverse_rational(x, PREFIX)
        check(all(z.denominator == 1 and z > 0 for z in states)
              and states[-1] == 27 * (17 + 2 ** 19 * t) - 1,
              "prefix_actual_source_controls")


def run_controls():
    examples = []
    previous_slope = None
    for r in range(9, 33):
        t, w, x, y = family_parameters(r)
        word = PREFIX + "O" * r
        a, b = affine(word)
        check(valuation(17 + 2 ** 19 * t, 3) == r - 2
              and pow(2, r, 9) * w % 9 == 7,
              "exact_residue_and_normalized_unit")
        check(a == F(2 ** (19 + r), 3 ** (9 + r))
              and b == -F(1451263 * 2 ** r + 3 ** (9 + r),
                           3 ** (9 + r)),
              "full_inverse_affine_identity")
        check(0 < a < 1 and b < 0
              and (previous_slope is None or a == previous_slope * F(2, 3)),
              "uniform_size_slope_and_offset")
        previous_slope = a
        check(inverse_progression(x, 3 ** (12 + r), word)
              == (y, 27 * 2 ** (19 + r)),
              "whole_family_coefficientwise_inverse_guards")
        for v in (0, 1, 17):
            xx = x + 3 ** (12 + r) * v
            yy = y + 27 * 2 ** (19 + r) * v
            endpoint, bits = walk(yy, len(word))
            check(endpoint == xx and bits == forward_bits(word),
                  "complete_forward_word_and_orientation")
            check(0 < yy < xx and xx % 3 ** 12 == 20
                  and yy % 27 == 20 and yy == a * xx + b,
                  "strict_smaller_same_set_progression")
        if r <= 12:
            examples.append({"r": r, "t_residue": t,
                             "t_modulus": 3 ** r,
                             "x_base": x, "x_step": 3 ** (12 + r),
                             "y_base": y, "y_step": 27 * 2 ** (19 + r)})
    check(examples[0] == {"r": 9, "t_residue": 14234,
                          "t_modulus": 19683,
                          "x_base": 7564531214,
                          "x_step": 10460353203,
                          "y_base": 5241303551,
                          "y_step": 7247757312},
          "first_displayed_family")
    t, w, x, y = family_parameters(8)
    check(t == 383 and x == 203541923 and y == 211544831
          and y > x and y % 27 == 20
          and walk(y, 27) == (x, forward_bits(PREFIX + "O" * 8)),
          "lower_run_boundary_negative_size_control")
    return examples


def leftovers_controls():
    units = (1, 2, 4, 5, 7, 8)
    for b in range(11):
        accepted = 0
        for unit in units:
            modulus = 3 ** (b + 2)
            t = ((3 ** b * unit - 17) * pow(2, -19, modulus)) % modulus
            value = 17 + 2 ** 19 * t
            w = value // 3 ** b
            check(valuation(value, 3) == b and w % 9 == unit,
                  "valuation_and_unit_leftover_partition")
            r = b + 2
            y = inverse_rational(20 + 3 ** 12 * t, PREFIX + "O" * r)[-1]
            condition = pow(2, r, 9) * w % 9 == 7
            check(y.denominator == 1 and y > 0
                  and (y.numerator % 27 == 20) == condition,
                  "unit_membership_condition_is_necessary")
            if b >= 7 and condition:
                accepted += 1
                check(t % 3 ** r == parameter_class(r)[0],
                      "exact_family_filter_matches_class")
        check(accepted == (1 if b >= 7 else 0),
              "one_accepted_of_six_unit_classes_at_eligible_depth")


def intersection_controls():
    examples = []
    for h in (1, 2, 5, 17, 52):
        binary = 64 ** h
        repeated_residue = -405 * pow(17 * 3 ** 12, -1, binary) % binary
        for r in (9, 10, 17, 31):
            tr, ternary = parameter_class(r)
            t = crt(tr, ternary, repeated_residue, binary)
            x = 20 + 3 ** 12 * t
            modulus = 3 ** (12 + r) * binary
            w = (17 + 2 ** 19 * t) // 3 ** (r - 2)
            y = 3 * 2 ** r * w - 1
            check(t % ternary == tr and t % binary == repeated_residue
                  and (17 * x + 65) % binary == 0,
                  "coprime_parameter_crt_intersection")
            direct_word = PREFIX + "O" * r
            yy, ystep = inverse_progression(x, modulus, direct_word)
            check(yy == y and ystep == 27 * 2 ** (19 + r) * binary,
                  "intersected_family_coefficientwise_inverse_guards")
            for v in (0, 1, 7):
                xx = x + modulus * v
                yy = y + ystep * v
                z, bits = walk(xx, 6 * h)
                check(bits == "111100" * h,
                      "actual_repeated_return_prefix")
                full_inverse = "EEOOOO" * h + direct_word
                states = inverse_rational(z, full_inverse)
                check(all(value.denominator == 1 and value > 0
                          for value in states)
                      and states[-1] == yy,
                      "endpoint_inverse_retains_free_source_digits")
                check(0 < yy < xx and yy % 27 == 20
                      and walk(yy, 19 + r)[0] == xx,
                      "crt_merger_to_original_smaller_source")
            if h == 1 and r == 9:
                check((x, y) == (624725370191, 432858984959),
                      "first_displayed_repeated_intersection")
                examples.append({"h": h, "r": r, "x": x, "y": y,
                                 "source_modulus": modulus})
    for h in (1, 3, 9, 52):
        binary = 64 ** h
        x = crt(20, 3 ** 13, -65 * pow(17, -1, binary) % binary, binary)
        check(x > 0 and x % 3 ** 13 == 20
              and walk(x, 6 * h)[1] == "111100" * h,
              "deeper_source_neighborhood_meets_every_repeat_depth")
        t = (x - 20) // 3 ** 12
        check(t % 3 == 0 and valuation(17 + 2 ** 19 * t, 3) == 0,
              "explicit_uncovered_subprogression_for_this_rule")
    return examples


def main():
    integrity_and_depth_controls()
    prefix_controls()
    examples = run_controls()
    leftovers_controls()
    intersections = intersection_controls()
    inputs = [HERE / "RESIDUAL_INVERSE_FAMILY.md", Path(__file__).resolve(),
              HERE / "report_fragment.tex",
              ROOT / "research_directions/sufficient-set-mergers-2026-12-08/expanding/EXPANDING_RETURN_CYLINDERS.md",
              ROOT / "research_directions/sufficient-set-mergers-2026-12-08/global/SUFFICIENT_SET_GLOBAL_BRIDGE.md"]
    receipt = {
        "status": "passed",
        "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "family_examples": examples,
        "repeat_intersections": intersections,
        "scope": "Exact bounded identity and guard controls; uniform results rely on ordinary proofs. No universal smaller-S coverage or historical suite replay.",
        "sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                   for p in inputs},
    }
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"],
                      "assertions": receipt["assertions"],
                      "bindings": len(receipt["sha256"])}))


if __name__ == "__main__":
    main()
