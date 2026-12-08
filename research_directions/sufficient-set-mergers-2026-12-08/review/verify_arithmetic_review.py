#!/usr/bin/env python3
"""Focused independent controls; no import of the primary implementation."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "AGENTS.md").is_file())
FINAL_ARITHMETIC = ROOT / "research_directions/sufficient-set-mergers-2026-12-08/arithmetic"
ARITHMETIC = FINAL_ARITHMETIC if FINAL_ARITHMETIC.is_dir() else HERE.parent / "arithmetic"
COUNTS = Counter()


def check(value, category):
    if not value:
        raise AssertionError(category)
    COUNTS[category] += 1


def valuation(x, p):
    assert x > 0
    exponent = 0
    while x % p == 0:
        x //= p
        exponent += 1
    return exponent


def lift(residue):
    choices = [a for a in range(18) if (2**a * residue) % 27 == 20]
    assert len(choices) == 1
    return choices[0]


def residue_v(v):
    # Solve the two coprime congruences by direct CRT, not a scanned table.
    mod4 = (-1)**v % 4
    mod9 = 7 * pow(pow(2, v - 2, 9), -1, 9) % 9
    return mod4 + 4 * ((mod9 - mod4) * pow(4, -1, 9) % 9)


def controls():
    units = [u for u in range(27) if u % 3]
    check(len({pow(2, a, 27) for a in range(18)}) == 18,
          "unit_lifts_and_projection")
    for u in units:
        j = lift(u)
        check(0 <= j < 18 and (2**j * u) % 27 == 20,
              "unit_lifts_and_projection")
        odd = u // 2**valuation(u, 2)
        projection = 2**lift(odd) * odd
        ray = [odd * 2**a for a in range(36) if odd * 2**a % 27 == 20]
        check(min(ray) == projection and len(ray) == 2,
              "unit_lifts_and_projection")
    for x in (20, 47, 128, 20 * 2**18, 47 * 2**36):
        exponent = valuation(x, 2)
        odd = x // 2**exponent
        projection = 2**lift(odd) * odd
        check(projection == x // 2**(18 * (exponent // 18)),
              "unit_lifts_and_projection")
        check((projection < x) == (exponent >= 18),
              "unit_lifts_and_projection")
    for k, expected_residue, expected_lift in ((0, 13, 17), (1, 4, 5), (2, 22, 11)):
        x, y = 27 * k + 20, 18 * k + 13
        check(y % 27 == expected_residue and lift(y) == expected_lift,
              "automatic_predecessor_negative_control")
        check(2**lift(y) * y >= 32 * y > x
              and 32 * y - x == 549 * k + 396,
              "automatic_predecessor_negative_control")

    pattern = {0: 1, 1: 23, 2: 25, 3: 35, 4: 13, 5: 11}
    for v in range(3, 21):
        w = residue_v(v)
        x, y = (3**v * w - 1) // 4, 3 * 2**(v - 2) * w - 1
        check(w == pattern[v % 6], "one_run_uniform_boundaries")
        check(x % 27 == y % 27 == 20 and valuation(y + 1, 2) == v - 2,
              "one_run_uniform_boundaries")
        before_even = 3**(v - 1) * w - 1
        check(valuation(before_even, 2) == 1
              and (3 * (before_even // 2) + 1) // 2 == x,
              "one_run_uniform_boundaries")
        check(0 < y < x and 4 * (x - y) == 3 * (3**(v - 1) - 2**v) * w + 3,
              "one_run_uniform_boundaries")
        check(3**(v + 2) > 27 * 2**v,
              "one_run_uniform_boundaries")
        bad_w = w + 12  # Preserve the mod4 and unit3 constraints, change the mod9 unit.
        bad_x = (3**v * bad_w - 1) // 4
        bad_y = 3 * 2**(v - 2) * bad_w - 1
        check(bad_x % 27 == 20 and valuation(4 * bad_x + 1, 3) == v
              and bad_y % 27 != 20,
              "same_valuation_wrong_unit_negative_control")
    for cutoff in (3, 4, 6, 9, 20):
        finite = sum((F(1, 3**(v - 1)) for v in range(3, cutoff + 1)), F(0))
        check(finite == F(1, 6) - F(1, 2 * 3**(cutoff - 1)),
              "density_sum_and_tail")
        check(F(1, 3**(cutoff - 2)) == 6 * (F(1, 6) - finite),
              "density_sum_and_tail")

    for h in (1, 2, 5, 9):
        binary_modulus = 64**h
        binary_residue = -65 * pow(17, -1, binary_modulus) % binary_modulus
        for v in (3, 4, 5, 9):
            w = residue_v(v)
            source_residue = (3**v * w - 1) // 4
            ternary_modulus = 3**(v + 2)
            shift = ((binary_residue - source_residue) * pow(ternary_modulus, -1, binary_modulus)) % binary_modulus
            x = source_residue + ternary_modulus * shift
            actual_w = (4 * x + 1) // 3**v
            y = 3 * 2**(v - 2) * actual_w - 1
            check(x % binary_modulus == binary_residue
                  and x % ternary_modulus == source_residue,
                  "source_cylinder_intersection")
            check(0 < y < x and y % 27 == x % 27 == 20
                  and pow(2, v - 2, 9) * actual_w % 9 == 7,
                  "source_cylinder_intersection")
            z = (81**h * (17 * x + 65) // 64**h - 65) // 17
            check(17 * z + 65 == 81**h * (17 * x + 65) // 64**h
                  and z % 27 == 20,
                  "input_vs_endpoint_scope")
            unit = (4 * z + 1) // 3**5
            check(valuation(4 * z + 1, 3) == 5 and unit % 9 == 1
                  and 8 * unit % 9 != 7,
                  "input_vs_endpoint_scope")

    x0, dx = 15616847, 34012224
    check((4 * x0 + 1) % 27 == 0 and ((4 * x0 + 1) // 27) % 9 == 4
          and 4 * dx % 3**5 == 0,
          "distinct_deeper_family_scope")
    check(2 * 4 % 9 != 7, "distinct_deeper_family_scope")
    # Independent coefficient check for the explicit common unresolved class.
    check(4 * 20 + 1 == 81 and 4 * 531441 == 81 * 26244
          and 26244 % 9 == 0 and 4 * 1 % 9 != 7,
          "common_unresolved_unit_scope")


def main():
    controls()
    count = sum(COUNTS.values())
    control_receipt = {"status": "passed", "assertions": count,
                       "categories": dict(sorted(COUNTS.items()))}
    controls_path = HERE / "arithmetic_controls.json"
    controls_path.write_text(json.dumps(control_receipt, indent=2, sort_keys=True) + "\n")
    reviewed = [ARITHMETIC / name for name in
                ("DYADIC_LIFTS_AND_RUN_FAMILY.md", "verify_dyadic_run_family.py",
                 "report_fragment.tex", "validation.json")]
    paths = reviewed + [HERE / "arithmetic_review.md", Path(__file__).resolve(), controls_path]
    receipt = {
        "status": "accepted_with_stated_hypotheses",
        "independent_assertions": count,
        "canonical_primary_assertions": 1421,
        "canonical_primary_suite_replayed_by_this_review": False,
        "scope": {
            "complete_authored_proof_checker_fragment_read": True,
            "uniform_claims_reviewed_as_ordinary_proofs": True,
            "source_and_endpoint_intersections_distinguished": True,
            "density_not_used_as_full_coverage": True,
            "external_sufficiency_theorem_reproved": False,
            "external_peer_review": False,
            "Lean_replay": False,
        },
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in paths},
    }
    (HERE / "arithmetic_review.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "independent_assertions": count,
                      "categories": control_receipt["categories"], "bindings": len(paths)}, sort_keys=True))


if __name__ == "__main__":
    main()
