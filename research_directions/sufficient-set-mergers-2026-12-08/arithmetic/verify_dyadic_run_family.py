#!/usr/bin/env python3
"""Exact controls for proved S-merger rules; not a coverage proof."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "research_directions").is_dir())
COUNTS = Counter()
POWERS = (1, 2, 4, 8, 16, 5, 10, 20, 13, 26, 25, 23, 19, 11, 22, 17, 7, 14)
LIFT = {residue: (7 - exponent) % 18
        for exponent, residue in enumerate(POWERS)}
W_PATTERN = {3: 35, 4: 13, 5: 11, 0: 1, 1: 23, 2: 25}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def valuation(n, prime):
    if n <= 0:
        raise ValueError("positive input required")
    count = 0
    while n % prime == 0:
        n //= prime
        count += 1
    return count


def shortcut(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def walk(n, length):
    word = []
    for _ in range(length):
        word.append(str(n % 2))
        n = shortcut(n)
    return n, "".join(word)


def projection(n):
    if n <= 0 or n % 3 == 0:
        raise ValueError("positive integer coprime to three required")
    odd = n >> valuation(n, 2)
    return odd << LIFT[odd % 27]


def family_test(x):
    v = valuation(4 * x + 1, 3)
    if v < 3:
        return False
    w = (4 * x + 1) // 3 ** v
    return pow(2, v - 2, 9) * w % 9 == 7


def lifts():
    check(tuple(pow(2, j, 27) for j in range(18)) == POWERS
          and len(set(POWERS)) == 18 and pow(2, 18, 27) == 1,
          "complete_unit_cycle_modulo_27")
    for residue in POWERS:
        for block in (0, 1, 4, 17):
            u = residue + 27 * block
            j = LIFT[residue]
            check([a for a in range(18) if pow(2, a, 27) * u % 27 == 20] == [j],
                  "unique_least_unit_lift")
            check((u << j) % 27 == 20 and walk(u << j, j)[0] == u,
                  "unit_lift_exact_forward_merger")
            normalized = projection(u)
            odd = u >> valuation(u, 2)
            check(normalized % 27 == 20 and normalized <= 2 ** 17 * odd,
                  "canonical_dyadic_projection")
            check(all(projection(u << t) == normalized
                      for t in (0, 1, 17, 18, 47)),
                  "canonical_dyadic_projection")
            check([odd << a for a in range(18)
                   if (odd << a) % 27 == 20] == [normalized],
                  "canonical_dyadic_projection")
    for u in (3, 6, 9, 27, 81):
        check(all((u << j) % 27 != 20 for j in range(18)),
              "nonunit_lift_negative_control")
    for index in (0, 1, 6, 8, 9, 24):
        for blocks in (0, 1, 3):
            x = (27 * index + 20) << (18 * blocks)
            v = valuation(x, 2)
            normalized = projection(x)
            check(normalized == x >> (18 * (v // 18))
                  and normalized % 27 == 20,
                  "large_dyadic_exponents_reduce_in_S")
            check(normalized <= x and (normalized < x) == (v >= 18),
                  "large_dyadic_exponents_reduce_in_S")
    for k in (0, 1, 2, 3, 8, 9, 100, 1000000):
        x, u = 27 * k + 20, 18 * k + 13
        check(shortcut(u) == x and 0 < u < x
              and u % 27 in (13, 4, 22),
              "automatic_predecessor_membership_failure")
        check(LIFT[u % 27] == (17, 5, 11)[k % 3]
              and projection(u) >= 32 * u > x
              and 32 * u - x == 549 * k + 396,
              "automatic_predecessor_projection_still_too_large")


def run_families():
    examples = []
    for v in range(3, 49):
        solutions = [w for w in range(1, 37)
                     if w % 4 == (-1) ** v % 4
                     and pow(2, v - 2, 9) * w % 9 == 7]
        check(solutions == [W_PATTERN[v % 6]],
              "periodic_crt_parameter")
        w0 = solutions[0]
        x0, y0 = (3 ** v * w0 - 1) // 4, 3 * 2 ** (v - 2) * w0 - 1
        check(x0 % 27 == y0 % 27 == 20
              and 0 < x0 < 3 ** (v + 2),
              "run_progression_residue")
        for parameter in (0, 1, 2, 17):
            w = w0 + 36 * parameter
            x = (3 ** v * w - 1) // 4
            y = 3 * 2 ** (v - 2) * w - 1
            check(x == x0 + 3 ** (v + 2) * parameter
                  and y == y0 + 27 * 2 ** v * parameter,
                  "run_progression_coefficients")
            endpoint, word = walk(y, v)
            check(endpoint == x and word == "1" * (v - 2) + "01",
                  "complete_exact_parity_words")
            check(0 < y < x and 4 * (x - y)
                  == 3 * (3 ** (v - 1) - 2 ** v) * w + 3,
                  "strict_smaller_S_orientation")
            check(valuation(4 * x + 1, 3) == v and family_test(x),
                  "valuation_and_unit_membership_test")
        if v <= 8:
            examples.append({"v": v, "w0": w0, "x0": x0,
                             "x_step": 3 ** (v + 2), "y0": y0,
                             "y_step": 27 * 2 ** v,
                             "word": "1" * (v - 2) + "01"})
    for parameter in (0, 1, 7):
        states = [216 * parameter + 209]
        for _ in range(3):
            states.append(shortcut(states[-1]))
        check(states == [216 * parameter + 209, 324 * parameter + 314,
                         162 * parameter + 157, 243 * parameter + 236],
              "requested_calibration_full_path")
    return examples


def density_controls():
    records = []
    for cutoff in range(3, 10):
        size = 3 ** (cutoff - 1)
        counts = Counter()
        for k in range(size):
            x = 27 * k + 20
            v = valuation(4 * x + 1, 3)
            if v <= cutoff and family_test(x):
                counts[v] += 1
        check(dict(counts) == {v: 3 ** (cutoff - v)
                               for v in range(3, cutoff + 1)},
              "disjoint_finite_residue_classes")
        covered = sum(counts.values())
        expected = F(1, 6) - F(1, 2 * 3 ** (cutoff - 1))
        check(F(covered, size) == expected,
              "finite_density_formula")
        tail_containing_count = sum(
            (4 * (27 * k + 20) + 1) % 3 ** (cutoff + 1) == 0
            for k in range(size))
        check(F(tail_containing_count, size) == F(1, 3 ** (cutoff - 2)),
              "containing_tail_density_bound")
        records.append({"through_v": cutoff, "period_in_S_indices": size,
                        "covered_residues": covered,
                        "relative_density": str(expected),
                        "containing_tail_density": str(F(1, 3 ** (cutoff - 2)))})
    return records


def expanding_cylinder_controls():
    records = []
    for repetitions in range(1, 7):
        modulus = 64 ** repetitions
        k0 = (-405 * pow(459, -1, modulus)) % modulus
        for parameter in (0, 1, 3):
            x = 20 + 27 * (k0 + modulus * parameter)
            z, word = walk(x, 6 * repetitions)
            check(word == "111100" * repetitions,
                  "legitimate_expanding_word_controls")
            check(z % 27 == 20
                  and 17 * z + 65
                  == 81 ** repetitions * (17 * x + 65) // 64 ** repetitions,
                  "retained_expanding_fixed_point_identity")
            v = valuation(4 * z + 1, 3)
            w = (4 * z + 1) // 3 ** v
            check(v == 5 and w % 9 == 1 and not family_test(z),
                  "uniform_run_family_exclusion_on_expanding_endpoints")
        records.append({"repetitions": repetitions, "least_source_in_test": 20 + 27 * k0,
                        "source_step": 27 * modulus})
    for repetitions in range(1, 6):
        binary_modulus = 64 ** repetitions
        for v in range(3, 9):
            ternary_modulus = 3 ** (v + 2)
            w0 = W_PATTERN[v % 6]
            residue = (3 ** v * w0 - 1) // 4
            shift = (-(17 * residue + 65)
                     * pow(17 * ternary_modulus, -1, binary_modulus)) % binary_modulus
            x = residue + ternary_modulus * shift
            w = (4 * x + 1) // 3 ** v
            y = 3 * 2 ** (v - 2) * w - 1
            check(x % ternary_modulus == residue
                  and (17 * x + 65) % binary_modulus == 0,
                  "exact_coprime_cylinder_intersections")
            check(walk(x, 6 * repetitions)[1] == "111100" * repetitions,
                  "exact_coprime_cylinder_intersections")
            check(walk(y, v) == (x, "1" * (v - 2) + "01")
                  and 0 < y < x and x % 27 == y % 27 == 20,
                  "smaller_merger_inside_long_expanding_cylinder")
    for repetitions in (1, 3):
        binary_modulus = 64 ** repetitions
        k0 = (-405 * pow(459, -1, binary_modulus)) % binary_modulus
        x0, step = 20 + 27 * k0, 27 * binary_modulus
        for cutoff in (3, 5, 7):
            size = 3 ** (cutoff - 1)
            counts = Counter()
            for parameter in range(size):
                x = x0 + step * parameter
                v = valuation(4 * x + 1, 3)
                if v <= cutoff and family_test(x):
                    counts[v] += 1
            check(dict(counts) == {v: 3 ** (cutoff - v)
                                   for v in range(3, cutoff + 1)},
                  "relative_density_inside_fixed_binary_cylinder")
    source0, source_step = 15616847, 34012224
    check(valuation(4 * source0 + 1, 3) == 3
          and ((4 * source0 + 1) // 27) % 9 == 4
          and (4 * source_step) % 3 ** 5 == 0,
          "deeper_companion_progression_is_disjoint")
    return records


def main():
    lifts()
    families = run_families()
    densities = density_controls()
    expanding = expanding_cylinder_controls()
    files = [HERE / "DYADIC_LIFTS_AND_RUN_FAMILY.md", Path(__file__).resolve()]
    fragment = HERE / "report_fragment.tex"
    if fragment.is_file():
        files.append(fragment)
    for path in files:
        if any(b < 32 and b not in (9, 10, 13) for b in path.read_bytes()):
            raise AssertionError("unexpected control character: " + str(path))
    receipt = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "first_six_families": families,
        "finite_density_controls": densities,
        "expanding_word_controls": expanding,
        "scope": {
            "shortcut_map": "even n/2, odd (3n+1)/2",
            "sufficient_set": "positive integers congruent to20 modulo27",
            "uniform_claims_have_ordinary_proofs": True,
            "density_of_proved_rule_union_in_S": "1/6",
            "full_coverage_of_S_proved": False,
            "external_sufficient_set_theorem_reproved": False,
            "finite_inverse_search_extrapolated": False,
            "Collatz_conjecture_proved": False,
        },
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in files},
    }
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "assertions": receipt["assertions"],
                      "bindings": len(files), "first_six_families": families},
                     sort_keys=True))


if __name__ == "__main__":
    main()
