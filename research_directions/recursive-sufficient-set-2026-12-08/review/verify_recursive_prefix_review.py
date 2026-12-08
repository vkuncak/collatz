#!/usr/bin/env python3
"""Separate forward-affine audit of the recursive-prefix candidate."""

from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "research_directions").is_dir())
ARITH = HERE.parent / "arithmetic"
COUNTS = Counter()


def check(value, category, label):
    if not value:
        raise AssertionError(f"{category}: {label}")
    COUNTS[category] += 1


def forward_word(inverse):
    return "".join("1" if letter == "O" else "0" for letter in reversed(inverse))


def forward_affine(word):
    a, c, d = 1, 0, 1
    for bit in word:
        if bit == "1":
            a, c = 3 * a, 3 * c + d
        d *= 2
    return a, c, d


def forward_family(base, step, word, category, label):
    for i, bit in enumerate(word):
        check(base > 0 and base % 2 == int(bit) and step % 2 == 0,
              category, f"{label}: parity {i}")
        if bit == "1":
            base, step = (3 * base + 1) // 2, 3 * step // 2
        else:
            base, step = base // 2, step // 2
    return base, step


def walk(source, length):
    word = ""
    for _ in range(length):
        word += str(source % 2)
        source = (3 * source + 1) // 2 if source % 2 else source // 2
    return source, word


def prefix(n):
    z = 80
    inverse = "EE"
    for i in range(n - 3):
        check(z > 0 and z % 27 == 26 and z % 3 == 2,
              "actual_recursive_base_guards", f"N={n},block={i}")
        oz = (2 * z - 1) // 3
        choices = [v for v in (0, 6, 12) if (oz * 2**v) % 27 == 26]
        check(len(choices) == 1, "actual_recursive_base_guards", f"unique adjustment N={n},block={i}")
        v = choices[0]
        inverse += "O" + "E" * v
        z = oz * 2**v
    return inverse, z


def transition_controls():
    category = "three_residue_cases_and_all_positive_lifts"
    for residue, expected in ((26, 12), (53, 6), (80, 0)):
        for lift in (0, 1, 2, 7):
            z = residue + 81 * lift
            oz = (2 * z - 1) // 3
            choices = [v for v in (0, 6, 12) if oz * 2**v % 27 == 26]
            check(z % 3 == 2 and oz > 0 and choices == [expected],
                  category, f"residue={residue},lift={lift}")
    check(pow(2, 6, 27) == 10 and pow(2, 12, 27) == 19,
          category, "exact correcting powers")


def source_class_from_forward(n, inverse, r):
    word = forward_word(inverse + "O" * r)
    a, c, d = forward_affine(word)
    rhs = 20 * a + c - 20 * d
    assert rhs % (3**n) == 0
    s = (rhs // 3**n) * pow(d, -1, 3**r) % (3**r)
    x = 20 + 3**n * s
    assert (d * x - c) % a == 0
    y = (d * x - c) // a
    return word, a, c, d, s, x, y


def complete_controls():
    records = []
    families = {}
    for n in (3, 4, 5, 12, 13, 20):
        inverse, z = prefix(n)
        k, length, u = n - 3, len(inverse), (z + 1) // 27
        a, c, d = forward_affine(forward_word(inverse))
        check(inverse.count("O") == k and length <= 2 + 13 * k
              and a == 3**k and d == 2**length and c >= 0
              and d * 20 - c == a * z and z == 27 * u - 1 and u >= 1,
              "prefix_affine_and_length", f"N={n}")
        check(forward_family(z, 27 * d, forward_word(inverse),
                             "whole_prefix_source_progression", f"N={n}")
              == (20, 3**n),
              "whole_prefix_source_progression", f"endpoint N={n}")
        local_r = max(3, 2 * length - 3 * k)
        uniform_r = 4 + 23 * k
        check(uniform_r >= local_r and length + uniform_r <= 6 + 36 * k
              and k + uniform_r == 4 + 24 * k,
              "uniform_budget_and_exact_odd_count", f"N={n}")
        for r in sorted({local_r, uniform_r}):
            word, aa, cc, dd, s, x, y = source_class_from_forward(n, inverse, r)
            check(aa == 3 ** (k + r) and dd == 2 ** (length + r)
                  and cc == 2**r * c + 3**k * (3**r - 2**r) and cc > 0,
                  "complete_forward_affine_reconstruction", f"N={n},r={r}")
            check(2 * (length + r) <= 3 * (k + r)
                  and dd**2 <= 8 ** (k + r) < 9 ** (k + r) and dd < aa,
                  "exact_strict_contraction", f"N={n},r={r}")
            expected_s = (7 * 3 ** (r - 2) * pow(2, -r, 3**r) - u) * pow(2, -length, 3**r) % (3**r)
            value = u + d * s
            w = value // 3 ** (r - 2)
            check(s == expected_s and value == 3 ** (r - 2) * w
                  and w > 0 and w % 3 != 0 and pow(2, r, 9) * w % 9 == 7,
                  "forward_derived_parameter_class_and_exact_unit", f"N={n},r={r}")
            check(y == 3 * 2**r * w - 1 and 0 < y < x and y % 27 == 20
                  and x % (3**n) == 20 and s != 0,
                  "original_source_and_same_set", f"N={n},r={r}")
            check(forward_family(y, 27 * dd, word,
                                 "whole_certificate_forward_guards", f"N={n},r={r}")
                  == (x, 3 ** (n + r)),
                  "whole_certificate_forward_guards", f"endpoint N={n},r={r}")
            check(27 * dd < 3 ** (n + r), "original_source_and_same_set",
                  f"whole progression slope N={n},r={r}")
            families[n, r] = (x, 3 ** (n + r), y, 27 * dd)
            records.append({"N": n, "k": k, "D": length, "r": r,
                            "direct_length": length + r,
                            "odd_count": k + r,
                            "source_bits": x.bit_length(), "target_bits": y.bit_length()})

    check(families[3, 4] == (1154, 2187, 911, 1728),
          "inverse_F_calibration_and_cross_N_overlap", "boundary calibration")
    check(families[3, 4] == families[4, 3],
          "inverse_F_calibration_and_cross_N_overlap", "different N need not be disjoint")
    return records


def joint_crt_controls():
    category = "independent_source_coordinate_CRT"
    for n, h in ((3, 1), (4, 15), (12, 3), (13, 15)):
        inverse, _ = prefix(n)
        k = n - 3
        r = 4 + 23 * k
        word, a, c, d, _, x0, _ = source_class_from_forward(n, inverse, r)
        ternary, binary = 3 ** (n + r), 64**h
        residue = -65 * pow(17, -1, binary) % binary
        x = x0 + ternary * ((residue - x0) * pow(ternary, -1, binary) % binary)
        y = (d * x - c) // a
        check(x > 0 and x % ternary == x0 and (17 * x + 65) % binary == 0
              and gcd(ternary, binary) == 1,
              category, f"joint source N={n},h={h}")
        check(walk(x, 6 * h)[1] == "111100" * h,
              category, f"actual repeated prefix N={n},h={h}")
        check(0 < y < x and y % 27 == 20 and walk(y, len(word)) == (x, word),
              category, f"actual direct certificate N={n},h={h}")
        check(forward_family(y, 27 * d * binary, word,
                             "whole_joint_progression", f"N={n},h={h}")
              == (x, ternary * binary),
              category, f"joint progression endpoints N={n},h={h}")


def negative_budget_control():
    category = "actual_membership_without_size_budget_negative_control"
    inverse, z = prefix(3)
    word, a, c, d, s, x, y = source_class_from_forward(3, inverse, 3)
    check((inverse, z, s, x, y) == ("EE", 80, 21, 587, 695)
          and d > a and x % 27 == y % 27 == 20 and y > x,
          category, "r=3 is too short despite same-set membership")
    check(walk(y, len(word)) == (x, word), category, "negative control is fully actual")
    check(forward_family(y, 27 * d, word, category, "too-short complete family")
          == (x, 3**6), category, "negative control extends to an entire progression")


def binary_cylinder_by_lifting(bits):
    residue = 0
    positive_shift = 1 << len(bits)
    for i in range(len(bits)):
        lifts = [residue, residue + (1 << i)]
        accepted = [candidate for candidate in lifts
                    if walk(candidate + positive_shift, i + 1)[1] == bits[:i + 1]]
        check(len(accepted) == 1, "binary_cylinder_by_actual_bit_lifting",
              f"length={len(bits)},bit={i}")
        residue = accepted[0]
    return residue


def arbitrary_and_common_binary_controls():
    category = "arbitrary_binary_word_and_common_remainder_refinements"
    cases = [(3, bits, None) for bits in ("0", "1", "101011", "111111", "0000000")]
    cases += [(13, "111100" * h + "0000011", h) for h in (1, 15, 53)]
    for n, bits, h in cases:
        inverse, z = prefix(n)
        k, length = n - 3, len(inverse)
        run = max(3, 2 * length - 3 * k)
        word, a, c, d, _, x0, _ = source_class_from_forward(n, inverse, run)
        ternary, binary = 3 ** (n + run), 1 << len(bits)
        residue = binary_cylinder_by_lifting(bits)
        x = x0 + ternary * ((residue - x0) * pow(ternary, -1, binary) % binary)
        period = ternary * binary
        y = (d * x - c) // a
        check(x > 0 and x % ternary == x0 and x % binary == residue
              and gcd(ternary, binary) == 1,
              category, f"exact whole CRT class N={n},length={len(bits)}")
        check(0 < y < x and y % 27 == x % 27 == 20
              and forward_family(y, 27 * d * binary, word,
                                 "common_refinement_ancestor_guards", f"binary length={len(bits)}")
              == (x, period),
              category, f"same direct smaller ancestor N={n},length={len(bits)}")

        current, step = x, period
        for i, bit in enumerate(bits):
            check(current % 2 == int(bit) and step % 2 == 0,
                  "common_refinement_source_forward_guards", f"length={len(bits)},time={i}")
            if bit == "1":
                current, step = (3 * current + 1) // 2, 3 * step // 2
            else:
                current, step = current // 2, step // 2
            if h is not None and h >= 15:
                check(current > x and step >= period,
                      "whole_common_refinement_finite_no_descent", f"h={h},time={i + 1}")
        if h is not None:
            value = 17 * x + 65
            nu = (value & -value).bit_length() - 1
            check(x % (3**13) == 20 and nu // 6 == h,
                  category, f"old common remainder and exact repeat count h={h}")
    check(3**60 > 2**95, category, "no-descent threshold witness")

    for n in (3, 4, 13, 20):
        inverse, z = prefix(n)
        u, d = (z + 1) // 27, 2 ** len(inverse)
        excluded = [s for s in range(3) if (u + d * s) % 3]
        check(len(excluded) == 2,
              "fixed_prefix_leftovers_for_all_eligible_runs", f"N={n}")
        for s0 in excluded:
            check((u + d * s0) % 3 != 0 and (3 * d) % 3 == 0,
                  "fixed_prefix_leftovers_for_all_eligible_runs", f"whole leftover N={n},s={s0}")


def main():
    transition_controls()
    records = complete_controls()
    joint_crt_controls()
    negative_budget_control()
    arbitrary_and_common_binary_controls()
    canonical = json.loads((ARITH / "validation.json").read_text())
    check(canonical["status"] == "passed" and canonical["assertions"] == 353,
          "canonical_receipt_inspected_without_replay", "primary control count")
    for relative, digest in canonical["sha256"].items():
        check(sha256((ROOT / relative).read_bytes()).hexdigest() == digest,
              "canonical_receipt_inspected_without_replay", relative)
    controls = {"status": "passed", "assertions": sum(COUNTS.values()),
                "categories": dict(sorted(COUNTS.items())),
                "selected_depth_and_run_records": records,
                "provenance": "Co-developer mathematical reconstruction; separate from primary and author-independent controls.",
                "canonical_primary_assertions_not_replayed": 353,
                "scope": "Separate exact controls of the full new arithmetic proof, not a broad suite or universal coverage proof."}
    (HERE / "recursive_prefix_controls.json").write_text(json.dumps(controls, indent=2) + "\n")
    inputs = [ROOT / "research_directions/sufficient-set-residuals-2026-12-08/FOLLOWUP_NOTE.md",
              ROOT / "research_directions/sufficient-set-residuals-2026-12-08/arithmetic/RESIDUAL_INVERSE_FAMILY.md",
              ROOT / "research_directions/sufficient-set-mergers-2026-12-08/expanding/EXPANDING_RETURN_CYLINDERS.md",
              ROOT / "research_directions/sufficient-set-residuals-2026-12-08/dynamics/POST_EXIT_RETURN_CYLINDERS.md",
              ARITH / "RECURSIVE_PREFIX_FAMILIES.md", ARITH / "verify_recursive_prefix.py", ARITH / "validation.json",
              HERE / "RECURSIVE_PREFIX_REVIEW.md", Path(__file__).resolve(), HERE / "recursive_prefix_controls.json"]
    receipt = {"status": "accepted_with_stated_hypotheses",
               "co_developer_assertions": controls["assertions"],
               "author_independent_assertions": 0,
               "reviewed_full_new_arithmetic_proof": True,
               "current_report_inclusion_claimed": False,
               "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in inputs}}
    (HERE / "recursive_prefix_review.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "co_developer_assertions": controls["assertions"],
                      "bindings": len(inputs)}, indent=2))


if __name__ == "__main__":
    main()
