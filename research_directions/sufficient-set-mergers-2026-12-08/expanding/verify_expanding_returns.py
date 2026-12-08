#!/usr/bin/env python3
"""Exact repeated-word cylinders and bounded, residue-preserving merger search."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
COUNTS = Counter()
FAMILIES = (
    (1, 7594, 38051, "OEOOOEEEEOOEOEOOOOOO"),
    (1, 7767, 40211, "OEOOOEEEEOOEOOOEOOOO"),
    (1, 11669, 39779, "OEOOOEEOEEEOEOOOOOOO"),
    (1, 18435, 25955, "OEOOEEEEOEOOEOOOOOOO"),
    (2, 10285, 22499, "OEOOOEEEEOOEOEEOOEOOOOOOOO"),
)


def check(value, category, label):
    if not value:
        raise AssertionError(f"{category}: {label}")
    COUNTS[category] += 1


def v2(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def v3(x):
    assert x > 0
    count = 0
    while x % 3 == 0:
        x //= 3
        count += 1
    return count


def step(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def repeat_data(h):
    t = 15 * pow(64, -h, 17) % 17
    x0 = (27 * 64**h * t - 65) // 17
    z0 = (27 * 81**h * t - 65) // 17
    return t, x0, 27 * 64**h, z0, 27 * 81**h


def repeat_controls():
    category = "repeat_cylinders_and_exact_parity"
    records = []
    expected_inputs = (911, 13007, 3330767, 399692495, 15348191951, 218285396687)
    expected_outputs = (1154, 20837, 6752423, 1025524820, 49840506434, 897129115877)
    for h in range(13):
        t, x0, modulus, z0, zstep = repeat_data(h)
        check(t == (15, 9, 2, 8)[h % 4], category, f"periodic CRT coefficient {h}")
        check(x0 > 0 and x0 < modulus, category, f"least positive source {h}")
        check(x0 % 27 == z0 % 27 == 20, category, f"same set {h}")
        check((17 * x0 + 65) % 64**h == 0, category, f"dyadic cylinder {h}")
        check(17 * z0 + 65 == 27 * 81**h * t, category, f"terminal identity {h}")
        check(zstep == 3 ** (4 * h + 3), category, f"exact terminal progression {h}")
        if h:
            check(z0 > x0, category, f"expansion {h}")
        if 1 <= h <= 6:
            check(x0 == expected_inputs[h - 1], category, f"least input table {h}")
            check(z0 == expected_outputs[h - 1], category, f"least endpoint table {h}")
        for u in (0, 1, 2, 31, 64, 1001):
            x = x0 + modulus * u
            current = x
            for i in range(6 * h):
                parity = (1, 1, 1, 1, 0, 0)[i % 6]
                check(current % 2 == parity, category, f"parity {h},{u},{i}")
                if i % 6:
                    check(current % 27 != 20, category, f"no early S return {h},{u},{i}")
                else:
                    check(current % 27 == 20, category, f"S return anchor {h},{u},{i}")
                current = step(current)
            check(current == z0 + zstep * u, category, f"exact repeated endpoint {h},{u}")
            actual_h = v2(17 * x + 65) // 6
            check(actual_h == h + v2(t + 17 * u) // 6, category, f"maximal repeat count {h},{u}")
        split = Counter()
        for u in range(64):
            nu = v2(t + 17 * u)
            split[min(nu, 6)] += 1
        check([split[j] for j in range(7)] == [32, 16, 8, 4, 2, 1, 1],
              "exact_leftover_lifts", f"64-lift partition {h}")
        continuation = -t * pow(17, -1, 64) % 64
        check((t + 17 * continuation) % 64 == 0,
              "exact_leftover_lifts", f"continuing class {h}")
        next_t, next_x0, _, _, _ = repeat_data(h + 1)
        check(continuation == (33, 7, 30, 56)[h % 4]
              and 17 * continuation == 64 * next_t - t
              and x0 + modulus * continuation == next_x0,
              "exact_leftover_lifts", f"exact next-cylinder inclusion {h}")
        # Keep a genuinely unsolved class for the five displayed families at every h.
        k0 = (x0 - 20) // 27
        u0 = -k0 * pow(64**h, -1, 19683) % 19683
        leftover = x0 + modulus * u0
        check(((leftover - 20) // 27) % 19683 == 0,
              "exact_leftover_lifts", f"source class preserved {h}")
        check((17 * leftover + 65) % 64**h == 0,
              "exact_leftover_lifts", f"arbitrary repeat CRT {h}")
        leftover_t = (leftover - 20) // 531441
        check(4 * leftover + 1 == 81 * (1 + 26244 * leftover_t)
              and v3(4 * leftover + 1) == 4
              and ((4 * leftover + 1) // 81) % 9 == 1,
              "common_unresolved_source_class", f"outside infinite one-run family {h}")
        check(4 * ((4 * leftover + 1) // 81) % 9 != 7,
              "common_unresolved_source_class", f"exact one-run criterion fails {h}")
        source_k = (leftover - 20) // 27
        check(source_k % 19683 not in {row[1] for row in FAMILIES}
              and source_k % 9 != 8 and source_k % 81 != 42
              and source_k % 48 != 4,
              "common_unresolved_source_class", f"all current explicit families absent {h}")
        if h:
            check(leftover % 2 == 1, "common_unresolved_source_class", f"expanding versus even two-arm scope {h}")
        records.append({"h": h, "t_h": t, "least_input": x0,
                        "source_modulus": modulus, "least_endpoint": z0,
                        "endpoint_modulus": zstep,
                        "continuing_u_mod64": continuation,
                        "example_outside_five_families_and_OEO": leftover})
    return records


def inverse_affine(word):
    """Return a,b,c for y=(2^b*z-c)/3^a."""
    a = b = c = 0
    for letter in word:
        c *= 2
        if letter == "O":
            c += 3**a
            a += 1
        b += 1
    return a, b, c


def family_controls():
    records = []
    category = "uniform_merger_coefficient_certificates"
    for h, residue, const, word in FAMILIES:
        ternary_modulus = 27 * 19683
        ternary_base = 20 + 27 * residue
        dyadic_modulus = 64**h
        dyadic_residue = -65 * pow(17, -1, dyadic_modulus) % dyadic_modulus
        lift = ((dyadic_residue - ternary_base) * pow(ternary_modulus, -1, dyadic_modulus)) % dyadic_modulus
        x0 = ternary_base + ternary_modulus * lift
        xstep = ternary_modulus * dyadic_modulus
        B, A = x0, xstep
        for i, parity in enumerate((1, 1, 1, 1, 0, 0) * h):
            check(B % 2 == parity and A % 2 == 0, category,
                  f"whole source cylinder parity {h},{residue},{i}")
            if parity:
                B, A = (3 * B + 1) // 2, 3 * A // 2
            else:
                B, A = B // 2, A // 2
        z0, zstep = B, A
        for i, letter in enumerate(word):
            if letter == "E":
                B, A = 2 * B, 2 * A
            else:
                check(B % 3 == 2 and A % 3 == 0, category,
                      f"whole inverse cylinder divisibility {h},{residue},{i}")
                B, A = (2 * B - 1) // 3, 2 * A // 3
            check(B > 0 and A > 0, category, f"positive inverse cylinder {h},{residue},{i}")
        y0, ystep = B, A
        check(y0 % 27 == 20 and ystep % 27 == 0, category, f"smaller member lies in S {h},{residue}")
        check(0 < y0 < x0 and 0 < ystep < xstep, category,
              f"uniform strict decrease {h},{residue}")
        check(19683 * y0 == 16384 * x0 - const, category,
              f"constant identity {h},{residue}")
        check(19683 * ystep == 16384 * xstep, category,
              f"slope identity {h},{residue}")
        a, b, c = inverse_affine(word)
        slope = F(2**b * 81**h, 3**a * 64**h)
        intercept = F(2**b * 65 * (81**h - 64**h), 17 * 3**a * 64**h) - F(c, 3**a)
        check(slope == F(16384, 19683), category, f"independent composed slope {h},{residue}")
        check(intercept == -F(const, 19683), category, f"independent composed intercept {h},{residue}")
        for v in (0, 1, 17, 729):
            x, y, z = x0 + xstep * v, y0 + ystep * v, z0 + zstep * v
            current = y
            for letter in reversed(word):
                check(current % 2 == (letter == "O"), category,
                      f"independent forward parity {h},{residue},{v}")
                current = step(current)
            check(current == z, category, f"same forward orbit point {h},{residue},{v}")
            check(0 < y < x and x % 27 == y % 27 == 20,
                  category, f"goal's exact smaller-set condition {h},{residue},{v}")
        record = {"h_required": h, "k_residue_mod19683": residue,
                  "constant_c": const, "inverse_word": word,
                  "forward_parity_word_from_smaller_y": "".join("1" if c == "O" else "0" for c in reversed(word)),
                  "odd_inverse_steps": a, "total_inverse_steps": b,
                  "inverse_affine_c": c, "x0": x0, "x_step": xstep,
                  "z0": z0, "z_step": zstep, "y0": y0, "y_step": ystep}
        records.append(record)
    first = records[0]
    check((first["x0"], first["x_step"], first["z0"], first["z_step"],
           first["y0"], first["y_step"]) ==
          (15616847, 34012224, 19765073, 43046721, 12999359, 28311552),
          category, "displayed full progression")
    check(inverse_affine(FAMILIES[0][3]) == (13, 20, 4147091),
          category, "displayed inverse affine numerator")
    # Negative control: the automatic smaller predecessor is in a different set.
    residues = set()
    for k in range(3):
        x = 20 + 27 * k
        y = (2 * x - 1) // 3
        check(3 * y == 2 * x - 1 and 0 < y < x, "same_set_scope", f"automatic predecessor {k}")
        residues.add(y % 27)
    check(residues == {4, 13, 22} and 20 not in residues,
          "same_set_scope", "outside-S predecessor excluded")
    for k in range(9):
        x = 20 + 27 * k
        y = (8 * x - 7) // 9
        check((y % 27 == 20) == (k == 8), "same_set_scope", f"baseline OEO class {k}")
    return records


def coverage_from_classes(classes, D):
    coverage = bytearray(3**D)
    for residue, depth in classes:
        modulus = 3**depth
        coverage[residue::modulus] = b"\1" * len(coverage[residue::modulus])
    return coverage


def search(h, D):
    """Enumerate inverse-word cylinder certificates, without losing leftovers."""
    _, x0, xstep, z0, zstep = repeat_data(h)
    odd_cap = 4 * h + D
    even_cap = 2 * h + (3**D).bit_length() - 1 - D
    # Current value B+A*v; original u=r+3^depth*v.
    stack = [(z0, zstep, 0, 0, 0, 0, "")]
    nodes = 0
    classes = {}
    while stack:
        B, A, residue, depth, odd, even, word = stack.pop()
        nodes += 1
        if word:
            common = gcd(A, 27)
            if (20 - B) % common == 0:
                refinement = 27 // common
                choice = 0 if refinement == 1 else ((20 - B) // common * pow(A // common, -1, refinement)) % refinement
                added_depth = {1: 0, 3: 1, 9: 2, 27: 3}[refinement]
                final_depth = depth + added_depth
                final_residue = residue + 3**depth * choice
                y0, ystep = B + A * choice, A * refinement
                source0, source_step = x0 + xstep * final_residue, xstep * 3**final_depth
                if final_depth <= D and ystep <= source_step and 0 < y0 < source0:
                    source_k = ((x0 - 20) // 27 + 64**h * final_residue) % 3**final_depth
                    key = source_k, final_depth
                    if key not in classes or len(word) < len(classes[key]):
                        classes[key] = word
        if even < even_cap:
            stack.append((2 * B, 2 * A, residue, depth, odd, even + 1, word + "E"))
        if odd < odd_cap:
            if A % 3 == 0:
                if (2 * B - 1) % 3 == 0:
                    stack.append(((2 * B - 1) // 3, 2 * A // 3,
                                  residue, depth, odd + 1, even, word + "O"))
            else:
                choice = (1 - 2 * B) * pow(2 * A, -1, 3) % 3
                stack.append(((2 * (B + A * choice) - 1) // 3, 2 * A,
                              residue + 3**depth * choice, depth + 1,
                              odd + 1, even, word + "O"))
    return nodes, classes, coverage_from_classes(classes, D)


def independent_word_oracle(h, D):
    """Small exhaustive word oracle using one final modular equation."""
    _, x0, xstep, z0, zstep = repeat_data(h)
    odd_cap = 4 * h + D
    even_cap = 2 * h + (3**D).bit_length() - 1 - D
    classes = {}
    examined = 0
    for length in range(1, odd_cap + even_cap + 1):
        for letters in product("EO", repeat=length):
            word = "".join(letters)
            odd = word.count("O")
            even = length - odd
            if odd > odd_cap or even > even_cap:
                continue
            examined += 1
            a, b, c = inverse_affine(word)
            coefficient = 2**b * zstep
            rhs = 20 * 3**a - 2**b * z0 + c
            modulus = 3 ** (a + 3)
            common = gcd(coefficient, modulus)
            if rhs % common:
                continue
            period = modulus // common
            residue = 0 if period == 1 else rhs // common * pow(coefficient // common, -1, period) % period
            depth = 0
            power = period
            while power > 1:
                assert power % 3 == 0
                power //= 3
                depth += 1
            if depth > D:
                continue
            y0 = F(2**b * (z0 + zstep * residue) - c, 3**a)
            ystep = F(2**b * zstep * period, 3**a)
            source0 = x0 + xstep * residue
            source_step = xstep * period
            if ystep <= source_step and 0 < y0 < source0:
                assert y0.denominator == ystep.denominator == 1
                source_k = ((x0 - 20) // 27 + 64**h * residue) % period
                classes[source_k, depth] = word
    return examined, coverage_from_classes(classes, D)


def search_controls():
    expected = {
        6: [154] * 7,
        8: [1541] * 7,
        10: [14425, 14439, 14442, 14442, 14442, 14442, 14442],
        12: [134532, 134954, 135052, 135054, 135054, 135054, 135054],
    }
    records = []
    for D, expected_counts in expected.items():
        baseline = None
        for h, expected_count in enumerate(expected_counts):
            nodes, classes, coverage = search(h, D)
            covered = sum(coverage)
            check(covered == expected_count, "bounded_inverse_cylinder_search", f"exact coverage D={D},h={h}")
            check(covered < 3**D, "bounded_inverse_cylinder_search", f"leftovers retained D={D},h={h}")
            check(all(0 <= r < 3**d and 0 <= d <= D for r, d in classes),
                  "bounded_inverse_cylinder_search", f"canonical retained classes D={D},h={h}")
            if h == 0:
                baseline = coverage
            new = sum(a and not b for a, b in zip(coverage, baseline))
            missing_baseline = sum(b and not a for a, b in zip(coverage, baseline))
            check(missing_baseline == 0, "bounded_inverse_cylinder_search", f"can undo known repeats D={D},h={h}")
            records.append({"D": D, "h": h, "odd_inverse_cap": 4 * h + D,
                            "even_inverse_cap": 2 * h + (3**D).bit_length() - 1 - D,
                            "nodes": nodes, "recorded_cylinders": len(classes),
                            "covered_k_classes": covered, "total_k_classes": 3**D,
                            "new_versus_h0": new,
                            "coverage_bitmap_sha256": sha256(coverage).hexdigest()})
    oracle_records = []
    for h, D in ((0, 3), (1, 3), (1, 4)):
        _, _, coverage = search(h, D)
        examined, oracle = independent_word_oracle(h, D)
        check(coverage == oracle, "independent_small_word_oracle", f"independent final-congruence oracle {h},{D}")
        oracle_records.append({"h": h, "D": D, "words_examined": examined,
                               "same_coverage": True})
    return records, oracle_records


def main():
    repeat_records = repeat_controls()
    families = family_controls()
    searches, oracle = search_controls()
    inputs = [HERE / "EXPANDING_RETURN_CYLINDERS.md", HERE / "report_fragment.tex", Path(__file__).resolve()]
    root = next(parent for parent in HERE.parents if (parent / "AGENTS.md").is_file())
    result = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "repeat_cylinders": repeat_records,
        "uniform_merger_families": families,
        "finite_search": searches,
        "small_independent_oracle": oracle,
        "scope": {
            "map": "T(x)=x/2 for even x; (3x+1)/2 for odd x",
            "set": "positive integers congruent to20 modulo27",
            "repeated_word": "111100",
            "uniform_repeat_cylinder_proof": True,
            "uniform_five_merger_family_proofs": True,
            "smaller_predecessor_outside_S_counted": False,
            "finite_search_implies_uniform_cover": False,
            "finite_plateau_extrapolated_beyond_h6": False,
            "uncovered_classes_proved_to_have_no_merger": False,
            "sufficient_set_coverage_theorem_proved_here": False,
            "Collatz_conjecture_proved": False,
            "external_peer_review_claimed": False,
        },
        "sha256": {str(path.relative_to(root)): sha256(path.read_bytes()).hexdigest() for path in inputs},
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "assertions": result["assertions"],
                      "categories": result["categories"], "finite_search_runs": len(searches),
                      "uniform_merger_families": len(families)}, sort_keys=True))


if __name__ == "__main__":
    main()
