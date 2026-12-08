#!/usr/bin/env python3
"""Independent targeted controls for geometry and direct source selection."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path
import importlib.util
import json
import sys


sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COMPONENT = HERE.parent
GEOMETRY = COMPONENT / "geometry"
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if value == 0:
        raise ValueError("zero has no finite valuation")
    value = abs(value)
    return (value & -value).bit_length() - 1


def cyclic_gap_pair(source, precision):
    """Different construction: the smallest cyclic gap of sorted residues."""
    modulus = 1 << precision
    count = 1 << (precision // 2)
    points = sorted((index * source % modulus, index) for index in range(count + 1))
    candidates = []
    for position, (residue, index) in enumerate(points):
        following_residue, following_index = points[(position + 1) % len(points)]
        gap = (following_residue - residue) % modulus
        difference = following_index - index
        candidates.append((gap, difference))
    gap, difference = min(candidates)
    return (difference, -gap) if difference > 0 else (-difference, gap)


def short_vector_controls():
    spec = importlib.util.spec_from_file_location("reviewed_geometry", GEOMETRY / "verify_odd_selection.py")
    author = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(author)
    cases = even_cases = 0
    for precision in (2, 3, 4, 5, 8, 9, 12, 13, 17, 18):
        modulus = 1 << precision
        sources = {-1, 1, 3, modulus // 2 - 1, modulus // 2 + 1,
                   pow(3, 181, modulus), pow(3, 372, modulus)}
        for source in sorted(sources):
            if source % 2 == 0:
                continue
            cases += 1
            a_value, d_value = cyclic_gap_pair(source, precision)
            upper_half = (precision + 1) // 2
            check(1 <= a_value <= 1 << (precision // 2)
                  and 0 < abs(d_value) < 1 << upper_half,
                  "independent_cyclic_gap_strict_box")
            check((a_value * source + d_value) % modulus == 0,
                  "independent_cyclic_gap_congruence")
            lost = v2(a_value)
            check(v2(d_value) == lost < precision,
                  "independent_coordinate_parity_precision")
            reduced_a, reduced_d = a_value >> lost, d_value >> lost
            common = gcd(reduced_a, abs(reduced_d))
            height = max(2, (reduced_a // common).bit_length(),
                         (abs(reduced_d) // common).bit_length())
            check(precision - lost >= upper_half
                  and height <= max(2, upper_half - lost),
                  "independent_integer_rounding_after_reduction")
            check((reduced_a * source + reduced_d) % (1 << (precision - lost)) == 0,
                  "independent_retained_precision_after_reduction")
            even_cases += bool(lost)
            if precision in (2, 3, 17, 18):
                original_a, original_d = author.pigeonhole(source, precision)
                check(1 <= original_a <= 1 << (precision // 2)
                      and 0 < abs(original_d) < 1 << upper_half
                      and (original_a * source + original_d) % modulus == 0,
                      "author_constructor_signed_and_outer_boundary_controls")
    check(even_cases > 0, "independent_even_pair_controls_present")
    # Boundary outside Proposition 1: it remains harmless and confirms why
    # the sharp B-1 statement is restricted to B>=3 rather than guessed at B=2.
    for precision in (1, 2):
        modulus = 1 << precision
        for source in range(1, modulus, 2):
            d_value = -1 if source % modulus == 1 else 1
            check((source + d_value) % modulus == 0
                  and max(2, 1, abs(d_value).bit_length()) == 2,
                  "small_precision_height_floor_boundary")
    DETAILS["cyclic_gap_controls"] = {
        "cases": cases, "even_pairs": even_cases,
        "method": "Smallest cyclic gap, independent of the author's bin collision construction.",
        "scope": "Signed free residues only; no actual source or guard assumption.",
    }


def sharp_norm_controls():
    for precision in (3, 4, 5, 8, 17, 32, 65, 128, 256):
        modulus = 1 << precision
        quarter = modulus // 4
        source = modulus // 2 + 1
        a_value, d_value = quarter - 1, quarter + 1
        check(a_value % 2 == d_value % 2 == 1 and gcd(a_value, d_value) == 1,
              "extremal_witness_primitive_odd")
        check((a_value * source + d_value) % modulus == 0
              and max(a_value, d_value) == quarter + 1,
              "extremal_witness_exact_norm")
        check(2 * (quarter - 1) < modulus // 2,
              "independent_sum_lower_bound_excludes_smaller_odd_box")
        check(2 * (quarter + 2) > modulus // 2,
              "odd_residue_set_cardinality_intersection")
        check(v2(2 * source - 2) == precision and v2(source - 1) == precision - 1,
              "extremal_even_pair_exact_one_bit_loss")
        if precision >= 4:
            exponent = 1 << (precision - 3)
            check(pow(3, exponent, modulus) == source,
                  "extremal_residue_modular_exponential_scope")
            check(exponent.bit_length() == precision - 2,
                  "extremal_exponent_is_exponential_in_precision")


def source_horizon_controls():
    check(3 ** 41 < 1 << 65, "independent_logarithm_upper_bracket")
    check(3 ** 12 > 1 << 19 and 3 ** 5 < 1 << 8,
          "author_logarithm_brackets")
    # This alternative margin uses 65/41, independently of the author's
    # 8/5 versus 19/12 comparison. Large L values remain symbolic integers.
    for L in (163, 164, 191, 192, 193, 1000, 2 * 3 ** 18 + 1, 10 ** 40):
        n = 17 * L // 8
        q = 16 + 3 * (n - 16) // 4
        check(q <= F(51 * L, 32) + 4, "independent_cut_floor_bound")
        comparison = F(19 * L, 32) - 30
        margin = L - 2 - F(65, 41) * comparison
        check(comparison > 0 and margin == F(77 * L, 1312) + F(1868, 41) > 0,
              "independent_nonvanishing_margin")
        check(F(19, 6) * (L + 18) - F(63 * L, 20) - F(58, 5)
              == F(L, 60) + F(227, 5), "author_margin_exact_identity")
    L = 163
    q = 16 + 3 * (17 * L // 8 - 16) // 4
    cap = (3 ** (L + q + 2)).bit_length() - 1 - L + 1
    for anchor in (16, 17, 207, q):
        source = 3 ** (L + anchor + 2)
        for precision in (2, 3, cap - 1, cap):
            check((1 << ((precision + 1) // 2)) < source,
                  "base_power_strictly_above_box_ceiling")
    DETAILS["source_cut_scope"] = {
        "base_L": L, "q": q, "formal_guard_cap": cap,
        "scope": "Conditional guard cap and exact power comparisons; no observed base guard through q is claimed.",
    }


def root_selection_controls():
    def eligible_bound(m):
        return max(0, (2100 * m) // 100304 + 1 - 25)

    check(eligible_bound(1194) == 0 and eligible_bound(1195) == 1,
          "eligibility_first_threshold_boundary")
    check(eligible_bound(658614) == 13764, "eligibility_current_ledger_threshold")
    check(25 * 100304 == 2507600 < 2100 * 1195 == 2509500,
          "eligibility_strict_weight_arithmetic")
    for q in (16, 40, 263, 493976):
        terminal = [a for a in range(max(16, q - 24), q + 1) if a > q - 25]
        check(len(terminal) <= 25, "terminal_anchor_count_including_final")
    constant = 1672036692832000
    check(constant == 2 * 22000 * 41 ** 6 * 8, "direct_pair_certificate_constant")
    for source_r in (4, 18, 4 + (1 << 54)):
        for height in (2, 3, 9):
            threshold = constant * height * (source_r + 2)
            check(threshold // (constant * (source_r + 2)) == height
                  and (threshold - 1) // (constant * (source_r + 2)) == height - 1,
                  "selection_height_floor_strict_boundary")
    # A signed zero pair need not have a row representation in the direct
    # lemma. Its odd reduction still has the exact large source denominator.
    for anchor in (16, 207, 263):
        exponent = 163 + anchor + 2
        source = 3 ** exponent
        for odd_multiplier in (-5, -1, 3):
            a_value, d_value = odd_multiplier, -odd_multiplier * source
            common = gcd(abs(a_value), abs(d_value))
            height = max(2, (abs(a_value) // common).bit_length(),
                         (abs(d_value) // common).bit_length())
            check(common == abs(odd_multiplier) and height > exponent,
                  "direct_pair_signed_zero_reduction")
            check(4 * 163 < constant * height * 6,
                  "direct_pair_zero_cap_exclusion")


def main():
    short_vector_controls()
    sharp_norm_controls()
    source_horizon_controls()
    root_selection_controls()
    canonical = json.loads((GEOMETRY / "validation.json").read_text())
    check(canonical["status"] == "passed" and canonical["assertions"] == 2224,
          "canonical_receipt_status")
    for relative, digest in canonical["sha256"].items():
        check(sha256((ROOT / relative).read_bytes()).hexdigest() == digest,
              "canonical_receipt_binding")
    controls = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())), "details": DETAILS,
        "scope": "Independent targeted arithmetic controls; no repeat of the author's all-residue minimum enumeration or a proof by finite sampling.",
    }
    (HERE / "geometry_controls.json").write_text(json.dumps(controls, indent=2) + "\n")
    inputs = (
        GEOMETRY / "ODD_COEFFICIENT_SELECTION.md", GEOMETRY / "verify_odd_selection.py",
        GEOMETRY / "report_fragment.tex", GEOMETRY / "validation.json",
        COMPONENT / "NEXT_SOURCE_STEP.md", COMPONENT / "selection_fragment.tex",
        COMPONENT / "arithmetic/PRECISION_CONSTRAINED_LATTICE.md",
        ROOT / "research_directions/source-cofactor-relations-2026-12-08/arithmetic/SMALL_COMBINATION_CERTIFICATE.md",
        HERE / "GEOMETRY_REVIEW.md", HERE / "verify_geometry_review.py",
        HERE / "geometry_controls.json",
    )
    review = {
        "status": "accepted_with_stated_hypotheses",
        "independent_assertions": controls["assertions"],
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in inputs},
        "canonical_receipt": {"assertions": canonical["assertions"],
                              "scope": "Receipt and bindings inspected; not added to the independent total."},
        "resolved_wording": [
            "Explicit existential quantifier in the universal odd-norm fragment.",
            "Outcome height B-1 statement restricted to B>=3.",
            "Root final scope restricted to this coefficientwise bookkeeping question under the witness hypothesis.",
        ],
        "limitations": [
            "The free extremal residue is not an actual high-charge source counterexample.",
            "The zero-exclusion lemma applies to the stated short box and source cut, not arbitrary combinations.",
            "The charge-to-small-pair implication and source-weight upper bound remain unproved.",
            "No external peer review, historical-suite replay, Lean replay or nonbase full source.",
        ],
    }
    (HERE / "geometry_review.json").write_text(json.dumps(review, indent=2) + "\n")
    print(json.dumps({"status": review["status"],
                      "independent_assertions": review["independent_assertions"],
                      "bindings": len(review["sha256"])}, indent=2))


if __name__ == "__main__":
    main()
