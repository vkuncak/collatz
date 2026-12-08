#!/usr/bin/env python3
"""Independent small and analytic controls; no large calibration rerun."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "AGENTS.md").is_file())
ASCENT = HERE.parent / "ascent"
COUNTS = Counter()


def check(value, category):
    if not value:
        raise AssertionError(category)
    COUNTS[category] += 1


def step(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def parity_residue(word):
    # Compile the formal affine word, then invert its odd coefficient mod2^b.
    odd = 0
    numerator_offset = 0
    for index, bit in enumerate(word):
        if bit:
            numerator_offset = 3 * numerator_offset + 2**index
            odd += 1
    modulus = 2**len(word)
    return -numerator_offset * pow(3**odd, -1, modulus) % modulus


def small_controls():
    for b in (1, 2, 4, 6):
        seen = set()
        records = []
        for word in product((0, 1), repeat=b):
            residue = parity_residue(word)
            n = 2**b + residue
            y, odd, remainder = n, 0, F(0)
            replayed = []
            for index in range(b):
                bit = y % 2
                replayed.append(bit)
                if bit:
                    remainder = remainder / 2 + F(1, 2 * 3**(odd + 1))
                    odd += 1
                else:
                    remainder /= 2
                y = step(y)
            check(tuple(replayed) == word,
                  "independent_affine_parity_cylinders")
            check(y == 3**odd * (F(n, 2**b) + remainder)
                  and 0 <= remainder < 1,
                  "affine_remainder_and_actual_endpoint")
            seen.add(residue)
            records.append((n, word))
        check(len(seen) == 2**b, "independent_affine_parity_cylinders")
        for h in sorted({0, b // 3, b}):
            N = 2**(b - h)
            sample = sorted(n for n, _ in records if (n + 1) % 2**h == 0)
            check(sample == [2**h * a - 1 for a in range(N + 1, 2 * N + 1)],
                  "exact_half_open_sample_boundaries")
            words = [w for n, w in records if n in sample]
            check(all(w[:h] == (1,) * h for w in words),
                  "exact_forced_prefix_and_binomial_window")
            counts = Counter(sum(w) for w in words)
            expected = {h + k: comb(b - h, k) for k in range(b - h + 1)}
            check(dict(counts) == expected,
                  "exact_forced_prefix_and_binomial_window")
            for a in (N + 1, 2 * N):
                n = 2**h * a - 1
                y = n
                for _ in range(h):
                    y = step(y)
                check(y == 3**h * a - 1,
                      "exact_initial_ascent_endpoints")
    # At b+1 the finite sample has too few equally weighted points for that binomial law.
    check(F(4 * comb(3, 0), 2**3).denominator != 1,
          "free_digit_window_negative_control")
    y, first = 7, None
    for t in range(1, 9):
        y = step(y)
        if first is None and y < 7:
            first = t
    check(first == 7 and y == 8 > 7,
          "first_descent_is_not_terminal_height")


def exponent_controls():
    check(3**7 < 2**12, "exact_logarithmic_witnesses")
    check(3**2 > 2**3, "exact_logarithmic_witnesses")
    check(3**18 < 2**29, "exact_logarithmic_witnesses")
    check(F(3, 2)**2 + 7 * F(3, 2) - 12 == F(3, 4) > 0,
          "uniform_strict_transfer_gap")
    for kappa in (F(3, 2), F(19, 12), F(65, 41), F(8, 5)):
        A = (2 + kappa) / 3
        eps0 = (12 - 7 * kappa) / (2 * (2 + kappa))
        for eps in (F(1, 100), F(1, 10), eps0):
            direct = F(5, 3) * (kappa / 2 - 1) + (1 + eps) * A - 1
            claimed = (7 * kappa - 12) / 6 + eps * A
            check(direct == claimed, "deadline_exponent_algebra")
        check((7 * kappa - 12) / 6 + eps0 * A == 0,
              "strict_error_threshold_boundary")
        one_translate = kappa / (2 + kappa)
        all_translates = 2 * kappa / (2 + kappa)
        for D in (F(1, 3), F(1, 2), F(4, 5), F(1), one_translate):
            ambient_exponent = A * (1 - D) - F(2, 3)
            gamma = (D * (2 + kappa) - kappa) / 3
            check(ambient_exponent == -gamma,
                  "fixed_translate_count_exponent")
            check((gamma > 0) == (D > one_translate),
                  "fixed_translate_count_exponent")
        eta = kappa / 2
        check(all_translates * (1 + eta) - 2 * eta == 0,
              "literal_simultaneous_transfer_boundary")
        check(all_translates / (2 - all_translates) == eta,
              "literal_simultaneous_transfer_boundary")
        check(2 * eps0 / kappa < one_translate,
              "uniform_strict_transfer_gap")
    for b in range(1, 16):
        h = b // 3
        check(2 * h <= b - h,
              "literal_eta_floor_boundary")
    # An exact example of the uniform-growth obstruction, epsilon=1/10,theta=1/4,C0=16.
    for B in (80, 160):
        j = B // 4
        sample_size = 2**(B - j)
        least = 2**B + 2**j - 1
        largest = 2**(B + 1) - 1
        check((least + 1) % 2**j == (largest + 1) % 2**j == 0
              and (largest - least) // 2**j + 1 == sample_size,
              "uniform_growth_forced_odd_samples")
        check(3**(10 * j) > 16**20 * 2**(2 * (B + 1)),
              "uniform_growth_forced_odd_samples")
        check(j <= B, "uniform_growth_forced_odd_samples")
    check(F(1, 4) * F(3, 2) / 2 > F(1, 10),
          "uniform_growth_forced_odd_samples")
    check((1 - F(1, 4)) - (1 - F(1, 3)) == F(1, 12) > 0,
          "uniform_growth_exception_exponent_comparison")


def main():
    small_controls()
    exponent_controls()
    count = sum(COUNTS.values())
    controls_receipt = {"status": "passed", "assertions": count,
                        "categories": dict(sorted(COUNTS.items()))}
    controls_path = HERE / "ascent_controls.json"
    controls_path.write_text(json.dumps(controls_receipt, indent=2, sort_keys=True) + "\n")
    paths = [ASCENT / name for name in
             ("LONG_ASCENT_TRANSFER.md", "report_fragment.tex", "verify_long_ascent.py", "validation.json")]
    canonical = json.loads((ASCENT / "validation.json").read_text())
    if canonical["status"] != "passed" or canonical["assertions"] != 626:
        raise AssertionError("unexpected canonical receipt")
    paths += [HERE / "ascent_review.md", Path(__file__).resolve(), controls_path]
    receipt = {
        "status": "accepted_with_stated_hypotheses",
        "independent_assertions": count,
        "canonical_primary_assertions": canonical["assertions"],
        "canonical_primary_suite_replayed_by_this_review": False,
        "large_calibration_samples_replayed_by_this_review": False,
        "primary_source_check": {
            "url": "https://arxiv.org/html/2402.03276v3#S2",
            "version_date": "2024-08-13",
            "method": "independent retrieval and reading of HTML statement",
            "checked": ["Definition2.6", "Lemma2.13"],
            "full_preprint_proof_audit": False,
        },
        "scope": {
            "uniform_analytic_claims_accepted": True,
            "exact_initial_sample_endpoints_checked": True,
            "relative_two_b_descent_limit_proved": False,
            "all_progression_methods_excluded": False,
            "external_peer_review": False,
            "Lean_replay": False,
        },
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in paths},
    }
    (HERE / "ascent_review.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "independent_assertions": count,
                      "categories": controls_receipt["categories"], "bindings": len(paths)}, sort_keys=True))


if __name__ == "__main__":
    main()
