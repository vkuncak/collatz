#!/usr/bin/env python3
"""Focused exact controls for recursive inverse-prefix families."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "research_directions").is_dir())
COUNTS = Counter()
CORRECTION = {80: 0, 53: 6, 26: 12}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def valuation(value, prime):
    if value <= 0:
        raise ValueError("positive valuation input required")
    count = 0
    while value % prime == 0:
        value //= prime
        count += 1
    return count


def prefix(n):
    if n < 3:
        raise ValueError("N must be at least three")
    word, z, choices = "EE", 80, []
    for _ in range(n - 3):
        v = CORRECTION[z % 81]
        if z % 3 != 2:
            raise AssertionError("base inverse guard")
        z = ((2 * z - 1) // 3) * 2 ** v
        word += "O" + "E" * v
        choices.append(v)
    return {"N": n, "k": n - 3, "D": len(word), "word": word,
            "Z": z, "U": (z + 1) // 27, "choices": choices}


def inverse_affine(word):
    power, constant, odd = 1, 0, 0
    for letter in word:
        power *= 2
        if letter == "O":
            constant = 2 * constant + 3 ** odd
            odd += 1
        else:
            constant *= 2
    return power, constant, 3 ** odd


def reverse_bits(word):
    return "".join("1" if c == "O" else "0" for c in reversed(word))


def forward_affine(bits):
    slope, offset = F(1), F(0)
    for bit in bits:
        if bit == "1":
            slope, offset = 3 * slope / 2, (3 * offset + 1) / 2
        else:
            slope, offset = slope / 2, offset / 2
    return slope, offset


def inverse_progression(word, base, period):
    for letter in word:
        if letter == "O":
            if base % 3 != 2 or period % 3:
                return None
            base, period = (2 * base - 1) // 3, 2 * period // 3
        else:
            base, period = 2 * base, 2 * period
        if base <= 0 or period <= 0:
            return None
    return base, period


def forward_progression(bits, base, period):
    states = [(base, period)]
    for bit in bits:
        if base % 2 != int(bit) or period % 2:
            return None
        if bit == "1":
            base, period = (3 * base + 1) // 2, 3 * period // 2
        else:
            base, period = base // 2, period // 2
        if base <= 0 or period <= 0:
            return None
        states.append((base, period))
    return states


def actual_walk(source, length):
    values, bits = [source], ""
    for _ in range(length):
        bits += str(source % 2)
        source = source // 2 if source % 2 == 0 else (3 * source + 1) // 2
        values.append(source)
    return values, bits


def parameters(data, run):
    modulus = 3 ** run
    s = ((7 * 3 ** (run - 2) * pow(2, -run, modulus) - data["U"])
         * pow(2, -data["D"], modulus)) % modulus
    w = (data["U"] + 2 ** data["D"] * s) // 3 ** (run - 2)
    x = 20 + 3 ** data["N"] * s
    y = 3 * 2 ** run * w - 1
    return s, w, x, y


def crt(a, m, b, n):
    return (a + m * ((b - a) * pow(m, -1, n) % n)) % (m * n)


def parity_residue(bits):
    coefficient, constant = 1, 0
    for i, bit in enumerate(bits):
        if bit == "1":
            coefficient *= 3
            constant = 3 * constant + 2 ** i
    modulus = 2 ** len(bits)
    return -constant * pow(coefficient, -1, modulus) % modulus


def recursive_controls():
    for residue, expected_odd, correction in ((80, 26, 0), (53, 8, 6), (26, 17, 12)):
        check((2 * residue - 1) // 3 % 27 == expected_odd
              and expected_odd * pow(2, correction, 27) % 27 == 26,
              "complete_recursive_residue_table")
    records = []
    for n in range(3, 19):
        data = prefix(n)
        d, k, z = data["D"], data["k"], data["Z"]
        power, constant, denominator = inverse_affine(data["word"])
        check(d <= 2 + 13 * k and data["word"].count("O") == k
              and z > 0 and z % 27 == 26,
              "prefix_counts_and_base_residue")
        check(power == 2 ** d and denominator == 3 ** k and constant >= 0
              and 20 * power - constant == denominator * z,
              "exact_prefix_affine_constant_and_sign")
        check(inverse_progression(data["word"], 20, 3 ** n)
              == (27 * data["U"] - 1, 27 * 2 ** d),
              "all_prefix_guards_on_whole_source_progression")
        forward_slope, forward_offset = forward_affine(reverse_bits(data["word"]))
        check(forward_slope == F(3 ** k, 2 ** d)
              and forward_offset == F(constant, 2 ** d),
              "reverse_forward_affine_crosscheck_of_prefix")
        canonical = 4 + 23 * k
        safe = max(3, 2 * d - 3 * k)
        check(canonical >= safe and d + canonical <= 6 + 36 * k
              and k + canonical == 4 + 24 * k,
              "uniform_linear_length_and_odd_count_budget")
        if n in (3, 4, 12, 13, 18):
            records.append({key: data[key] for key in ("N", "k", "D", "Z", "U")})
            records[-1].update({"safe_run": safe, "canonical_run": canonical})
    check(prefix(3)["word"] == "EE" and prefix(4)["word"] == "EEO"
          and prefix(13)["D"] == 72
          and prefix(13)["U"] == 58300820770368979,
          "selected_prefix_calibrations")
    return records


def family_controls():
    records = []
    for n in (3, 4, 5, 8, 12, 13, 18):
        data = prefix(n)
        d, k = data["D"], data["k"]
        _, constant, _ = inverse_affine(data["word"])
        safe = max(3, 2 * d - 3 * k)
        for run in sorted({safe, safe + 1, 4 + 23 * k}):
            s, w, x, y = parameters(data, run)
            word = data["word"] + "O" * run
            xstep, ystep = 3 ** (n + run), 27 * 2 ** (d + run)
            check(valuation(data["U"] + 2 ** d * s, 3) == run - 2
                  and pow(2, run, 9) * w % 9 == 7,
                  "exact_source_valuation_and_unit_condition")
            check(0 <= s < 3 ** run and 0 < x < xstep
                  and x % 3 ** n == 20 and y % 27 == 20,
                  "complete_source_class_and_same_set_membership")
            check(inverse_progression(word, x, xstep) == (y, ystep),
                  "whole_class_inverse_guards_and_target_progression")
            forward = forward_progression(reverse_bits(word), y, ystep)
            check(forward is not None and forward[-1] == (x, xstep),
                  "whole_class_actual_reversed_forward_word")
            offset = 2 ** run * constant + 3 ** k * (3 ** run - 2 ** run)
            check(offset > 0 and 3 ** (k + run) * y
                  == 2 ** (d + run) * x - offset,
                  "retained_full_inverse_offset")
            check(2 * (d + run) <= 3 * (k + run)
                  and 2 ** (2 * (d + run)) <= 8 ** (k + run)
                  < 9 ** (k + run),
                  "exact_integer_slope_margin")
            check(0 < y < x and 0 < ystep < xstep,
                  "uniform_strict_original_source_size")
            for v in (0, 2):
                xx, yy = x + xstep * v, y + ystep * v
                actual, bits = actual_walk(yy, len(word))
                check(actual[-1] == xx and bits == reverse_bits(word),
                      "direct_actual_forward_orientation_controls")
            if n in (3, 13) and run == safe:
                records.append({"N": n, "run": run, "x": x, "y": y,
                                "source_period": xstep, "target_period": ystep,
                                "word_length": len(word), "odd_count": k + run})
    return records


def boundaries_and_leftovers():
    a, b = prefix(3), prefix(4)
    aa, bb = parameters(a, 4), parameters(b, 3)
    check(aa[2:] == bb[2:] == (1154, 911)
          and a["word"] + "OOOO" == b["word"] + "OOO"
          and 3 ** (3 + 4) == 3 ** (4 + 3) == 2187,
          "distinct_neighborhoods_can_give_the_same_family")
    s, w, x, y = parameters(a, 3)
    check((s, x, y) == (21, 587, 695) and y > x
          and inverse_progression("EEOOO", x, 729) == (y, 864)
          and actual_walk(y, 5)[1] == "11100",
          "membership_and_actualness_do_not_replace_size_budget")
    for n in (3, 4, 8, 13):
        data = prefix(n)
        safe = max(3, 2 * data["D"] - 3 * data["k"])
        bval = safe - 2
        accepted = 0
        for unit in (1, 2, 4, 5, 7, 8):
            modulus = 3 ** (bval + 2)
            s = ((3 ** bval * unit - data["U"])
                 * pow(2, -data["D"], modulus)) % modulus
            value = data["U"] + 2 ** data["D"] * s
            w = value // 3 ** bval
            y = 3 * 2 ** (bval + 2) * w - 1
            condition = pow(2, bval + 2, 9) * unit % 9 == 7
            check(valuation(value, 3) == bval and w % 9 == unit
                  and (y % 27 == 20) == condition,
                  "normalized_unit_condition_is_exact")
            accepted += condition
        check(accepted == 1, "one_eligible_unit_out_of_six")
        unused = [s for s in range(3) if (data["U"] + 2 ** data["D"] * s) % 3]
        check(len(unused) == 2,
              "two_residue_classes_fail_every_allowed_run_at_fixed_N")
        for residue in unused:
            for lift in (0, 5):
                s = residue + 3 * lift
                check(valuation(data["U"] + 2 ** data["D"] * s, 3) == 0
                      and 2 < safe,
                      "explicit_unbounded_fixed_prefix_leftovers")


def binary_intersections():
    records = []
    cases = ((3, 1, False), (13, 1, False), (13, 15, False),
             (13, 1, True), (13, 15, True), (13, 53, True),
             (18, 15, True))
    for n, h, common in cases:
        data = prefix(n)
        d, k = data["D"], data["k"]
        run = max(3, 2 * d - 3 * k)
        _, _, source_class, _ = parameters(data, run)
        ternary = 3 ** (n + run)
        bits = "111100" * h + ("0000011" if common else "")
        binary = 2 ** len(bits)
        residue = parity_residue(bits)
        x = crt(source_class, ternary, residue, binary)
        period = ternary * binary
        check(0 < x < period and x % ternary == source_class
              and x % binary == residue,
              "coprime_full_source_crt")
        states = forward_progression(bits, x, period)
        check(states is not None and actual_walk(x, len(bits))[1] == bits,
              "whole_progression_binary_prefix_is_actual")
        s = (x - 20) // 3 ** n
        check(s % 3 ** run == parameters(data, run)[0]
              and (17 * x + 65) % 64 ** h == 0,
              "binary_guards_retain_ternary_run_condition")
        w = (data["U"] + 2 ** d * s) // 3 ** (run - 2)
        y = 3 * 2 ** run * w - 1
        inverse = data["word"] + "O" * run
        ystep = 27 * 2 ** (d + run) * binary
        check(inverse_progression(inverse, x, period) == (y, ystep)
              and 0 < y < x and y % 27 == 20,
              "same_smaller_ancestor_on_binary_refinement")
        if common:
            check(x % 3 ** 13 == 20
                  and valuation(17 * x + 65, 2) // 6 == h,
                  "selected_family_lies_in_prior_exact_common_remainder")
            if h >= 15:
                check(all(base > x and step_size >= period
                          for base, step_size in states[1:]),
                      "long_no_descent_prefix_coexists_with_smaller_ancestor")
        else:
            parameter_residue = -405 * pow(17 * 3 ** n, -1, 64 ** h) % 64 ** h
            check(s % 64 ** h == parameter_residue,
                  "explicit_repeated_word_parameter_congruence")
        records.append({"N": n, "h": h, "run": run,
                        "common_remainder_refinement": common,
                        "source_bit_length": x.bit_length(),
                        "target_bit_length": y.bit_length(),
                        "direct_inverse_length": len(inverse),
                        "specified_forward_prefix_length": len(bits)})
    check(3 ** 60 > 2 ** 95, "finite_no_descent_integer_threshold")
    return records


def main():
    prefix_examples = recursive_controls()
    family_examples = family_controls()
    boundaries_and_leftovers()
    intersections = binary_intersections()
    inputs = [HERE / "RECURSIVE_PREFIX_FAMILIES.md", Path(__file__).resolve(),
              ROOT / "research_directions/sufficient-set-residuals-2026-12-08/FOLLOWUP_NOTE.md",
              ROOT / "research_directions/sufficient-set-residuals-2026-12-08/arithmetic/RESIDUAL_INVERSE_FAMILY.md",
              ROOT / "research_directions/sufficient-set-residuals-2026-12-08/dynamics/POST_EXIT_RETURN_CYLINDERS.md"]
    receipt = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "prefix_examples": prefix_examples,
        "family_examples": family_examples,
        "binary_intersections": intersections,
        "scope": "Focused exact controls for the ordinary uniform proofs. N is a neighborhood, not exact valuation; cross-N classes can overlap. No whole-class or universal smaller-S coverage.",
        "sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                   for p in inputs},
    }
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"],
                      "assertions": receipt["assertions"],
                      "bindings": len(receipt["sha256"])}))


if __name__ == "__main__":
    main()
