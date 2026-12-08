#!/usr/bin/env python3
"""Exact controls for growing post-exit returns; no whole-class coverage claim."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "research_directions").is_dir())
COUNTS = Counter()
FWORD = "111100"
WORDS = ["".join(w) for w in product("01", repeat=6)]


def check(value, category, label):
    if not value:
        raise AssertionError(f"{category}: {label}")
    COUNTS[category] += 1


def v2(value):
    assert value > 0
    return (value & -value).bit_length() - 1


def shortcut(value):
    return (3 * value + 1) // 2 if value & 1 else value // 2


def affine(word):
    odd = 0
    constant = 0
    for i, bit in enumerate(word):
        if bit == "1":
            odd += 1
            constant = 3 * constant + (1 << i)
    return 3**odd, constant, 1 << len(word), odd


def cylinder(word, n=12):
    coefficient, constant, denominator, odd = affine(word)
    binary_residue = -constant * pow(coefficient, -1, denominator) % denominator
    ternary_modulus = 3**n
    source_parameter = (binary_residue - 20) * pow(ternary_modulus, -1, denominator) % denominator
    source = 20 + ternary_modulus * source_parameter
    period = ternary_modulus * denominator
    assert 0 < source < period
    endpoint_numerator = coefficient * source + constant
    assert endpoint_numerator % denominator == 0
    return source, period, endpoint_numerator // denominator, 3 ** (n + odd)


def actual_family(word, source, period, category, label):
    """Each parity check holds for all source + period*v, v >= 0."""
    current = source
    slope = period
    for i, bit in enumerate(word):
        expected = int(bit)
        check(current > 0 and current % 2 == expected and slope % 2 == 0,
              category, f"{label}: universal parity at {i}")
        if expected:
            current = (3 * current + 1) // 2
            slope = 3 * slope // 2
        else:
            current //= 2
            slope //= 2
    return current, slope


def word_residue(word):
    residue = 20
    for bit in word:
        residue = ((3 * residue + 1) if bit == "1" else residue) * 14 % 27
    return residue


def budget_controls():
    category = "exact_uniform_budget_witnesses"
    check(81**53 < 68 * 2**330, category, "offset-aware 52-return budget")
    check(81**53 > 2**336, category, "53-return fixed-18 failure")
    check(81**3 > 2**19, category, "remaining word-length lower bound")
    check(15309 < 16 * 1280, category, "six-step upper bound including offset")
    check(Fraction(65, 17 * 20) == Fraction(13, 68), category, "source lower boundary")
    for h in (1, 2, 3, 51, 52, 53, 54, 103, 104, 105, 520, 521):
        j = (h + 51) // 52
        a_power = Fraction(81**h, 64**h)
        ratio_bound = Fraction(81, 68) * a_power - Fraction(13, 68)
        check(ratio_bound < 2 ** (18 * j), category, f"budget at h={h}")
        check(a_power > 2 ** (h // 3), category, f"length obstruction at h={h}")
    # This independent scalar replay checks the additive bound on both branches.
    for source in range(1, 129):
        endpoint = source
        for _ in range(6):
            endpoint = shortcut(endpoint)
        check(64 * (endpoint + 1) <= 729 * (source + 1),
              "six_step_additive_bound", f"positive source {source}")
        if source >= 20:
            check(endpoint < 16 * source, "six_step_additive_bound",
                  f"size comparison at source {source}")


def residue_controls():
    category = "exit_residues_and_correction_lengths"
    powers = [20 * pow(2, d, 27) % 27 for d in range(4, 22)]
    check(len(set(powers)) == 18, category, "one representative of every unit")
    check(set(powers) == {r for r in range(27) if gcd(r, 27) == 1},
          category, "complete unit group")
    records = []
    for word in WORDS:
        residue = word_residue(word)
        matches = [d for d in range(4, 22) if 20 * pow(2, d, 27) % 27 == residue]
        check(gcd(residue, 27) == 1 and len(matches) == 1,
              category, f"unique correction for {word}")
        d = matches[0]
        check(residue * pow(2, -d, 27) % 27 == 20,
              category, f"corrected endpoint for {word}")
        if word != FWORD:
            records.append({"exit_word": word, "residue_mod27": residue, "d": d})
    check(len(records) == 63, category, "all and only exit words")
    return records


def exact_exit_partition_controls():
    category = "exact_64_lift_exit_partition"
    for n, h in ((3, 1), (12, 1), (12, 2), (12, 53)):
        start, period, _, _ = cylinder(FWORD * h, n)
        lifts = []
        for word in WORDS:
            x0, full_period, _, _ = cylinder(FWORD * h + word, n)
            check(full_period == 64 * period and (x0 - start) % period == 0,
                  category, f"binary lift N={n},h={h},w={word}")
            lifts.append((x0 - start) // period)
            repeat_count = v2(17 * x0 + 65) // 6
            check(repeat_count >= h + 1 if word == FWORD else repeat_count == h,
                  category, f"maximal initial repetition N={n},h={h},w={word}")
        check(set(lifts) == set(range(64)), category, f"bijection at N={n},h={h}")


def return_family_controls(residues):
    category = "whole_progression_actualness"
    data = {row["exit_word"]: row for row in residues}
    parameters = [(12, h, w) for h in (1, 2) for w in data]
    boundary_words = ("000000", "010101", "111101", "111111")
    parameters += [(n, h, w) for n, h in ((3, 52), (12, 53), (12, 104))
                   for w in boundary_words]
    selected = []
    for n, h, word in parameters:
        d = data[word]["d"]
        j = (h + 51) // 52
        k = 18 * j + d
        prefix = FWORD * h + word
        complete = prefix + "0" * k
        x0, xstep, y0, ystep = cylinder(complete, n)
        label = f"N={n},h={h},w={word},k={k}"
        got = actual_family(complete, x0, xstep, category, label)
        check(got == (y0, ystep), "whole_progression_affine_identities", label)
        check(x0 % (3**n) == 20 and xstep % (3**n) == 0
              and y0 % 27 == 20 and ystep % 27 == 0,
              "whole_progression_membership", label)
        check(0 < y0 < x0 and 0 < ystep < xstep,
              "whole_progression_strict_descent", label)
        check(v2(17 * x0 + 65) // 6 == h and v2(17 * xstep) >= 6 * (h + 1),
              "whole_progression_exact_exit", label)
        check(81**h < 2 ** (6 * h + 6 + k) and 6 + k >= h // 3 + 1,
              "remaining_length_scope", label)

        # This is an exact congruence argument, not enumeration of 2**k lifts.
        b0, bstep, z0, zstep = cylinder(prefix, n)
        check(gcd(zstep, 1 << k) == 1,
              "one_of_2_power_k_refinements", f"odd endpoint progression {label}")
        unique_lift = -z0 * pow(zstep, -1, 1 << k) % (1 << k)
        check(x0 == b0 + bstep * unique_lift and xstep == bstep * (1 << k),
              "one_of_2_power_k_refinements", f"unique refinement {label}")
        check((z0 + zstep * ((unique_lift + 1) % (1 << k))) % (1 << k) != 0,
              "one_of_2_power_k_refinements", f"adjacent lift not included {label}")

        selected.append({"N": n, "h": h, "exit_word": word,
                         "extra_even_steps": k, "source_bit_length": x0.bit_length(),
                         "endpoint_bit_length": y0.bit_length(),
                         "source_period_bit_length": xstep.bit_length()})
    return selected


def all_even_and_failure_controls():
    category = "all_even_exit_and_fixed_run_negative_control"
    example = None
    for h in (1, 2, 51, 52, 53, 104):
        k = 18 * ((h + 51) // 52)
        word = FWORD * h + "0" * k
        x0, xstep, y0, ystep = cylinder(word)
        got = actual_family(word, x0, xstep, category, f"h={h},k={k}")
        check(got == (y0, ystep) and 0 < y0 < x0 and 0 < ystep < xstep,
              category, f"coefficientwise descent h={h}")
        check(x0 % (3**12) == 20 and y0 % 27 == 20
              and v2(17 * x0 + 65) // 6 == h,
              category, f"residual membership and exact exit h={h}")
        if h == 1:
            example = [x0, xstep, y0, ystep]
    check(example == [5466127371023, 8916100448256, 26390333, 43046721],
          category, "printed h=1 family")

    word = FWORD * 53 + "0" * 18
    x0, xstep, y0, ystep = cylinder(word)
    got = actual_family(word, x0, xstep, category, "fixed18 h53 negative control")
    check(got == (y0, ystep) and y0 > x0 and ystep > xstep,
          category, "entire fixed18 progression expands")
    check(x0 % (3**12) == 20 and y0 % 27 == 20
          and v2(17 * x0 + 65) // 6 == 53,
          category, "negative control has actual residual source and S endpoint")
    return {"h1_family": {"x0": example[0], "xstep": example[1],
                          "y0": example[2], "ystep": example[3]},
            "fixed18_h53": {"source_bit_length": x0.bit_length(),
                             "endpoint_bit_length": y0.bit_length(),
                             "whole_progression_expands": True}}


def finite_parity_oracle():
    """Enumerate actual trajectories, independently of inverse-modular coding."""
    category = "independent_small_parity_cylinders"
    for length in range(1, 9):
        observed = {}
        for source in range(1 << length):
            current = source
            word = ""
            for _ in range(length):
                word += str(current & 1)
                current = shortcut(current)
            observed[word] = source
        check(len(observed) == 1 << length, category, f"bijection at length {length}")
        for word, source in observed.items():
            coefficient, constant, denominator, _ = affine(word)
            check(source == -constant * pow(coefficient, -1, denominator) % denominator,
                  category, f"exact cylinder {word}")


def density_controls(residues):
    category = "exact_refinement_count_and_shrinkage"
    leading = sum((Fraction(1, 2 ** row["d"]) for row in residues), Fraction()) / 63
    check(0 < leading < 1, category, "proper refinement count")
    for h in (1, 2, 52, 53, 104, 105):
        j = (h + 51) // 52
        density = sum((Fraction(1, 2 ** (18 * j + row["d"])) for row in residues), Fraction()) / 63
        check(density == leading / 2 ** (18 * j), category, f"exact count h={h}")
        next_density = leading / 2 ** (18 * ((h + 52 + 51) // 52))
        check(next_density == density / 2**18, category, f"52-step shrinkage h={h}")
    return {"leading_numerator": leading.numerator, "leading_denominator": leading.denominator,
            "factor": "2^(-18*ceil(h/52))", "coverage_of_whole_exit_class": False}


def common_leftover_controls():
    category = "common_leftover_and_finite_no_descent_prefix"
    check(3**60 > 2**95, category, "15-return lower bound before all five halvings")
    check(affine("000001")[:3] == (3, 32, 64), category, "six-bit exit affine identity")
    check(word_residue("000001") == 20, category, "exit already returns to S")
    records = []
    for h in (1, 2, 12, 13, 14, 15, 16, 52, 53):
        word = FWORD * h + "0000011"
        x0, xstep, y0, ystep = cylinder(word, 13)
        got = actual_family(word, x0, xstep, category, f"common leftover h={h}")
        check(got == (y0, ystep) and x0 % (3**13) == 20
              and v2(17 * x0 + 65) // 6 == h,
              category, f"actual common residual source h={h}")
        t0 = (x0 - 20) // (3**12)
        tstep = xstep // (3**12)
        check(t0 % 3 == tstep % 3 == 0 and (17 + 2**19 * t0) % 3 == 2,
              category, f"outside companion inverse family h={h}")
        z = x0
        for _ in range(6 * h):
            z = shortcut(z)
        check(v2(z) == 5 and shortcut(z // 32) % 2 == 1,
              category, f"exact five zeros and two odd steps h={h}")
        if h >= 15:
            current, slope = x0, xstep
            for i, bit in enumerate(word):
                if bit == "1":
                    current, slope = (3 * current + 1) // 2, 3 * slope // 2
                else:
                    current, slope = current // 2, slope // 2
                check(current > x0 and slope >= xstep,
                      category, f"whole progression above own source h={h},time={i + 1}")
        records.append({"h": h, "source_bit_length": x0.bit_length(),
                        "parity_length": len(word), "proved_no_descent_through_prefix": h >= 15})
    return records


def main():
    budget_controls()
    residues = residue_controls()
    exact_exit_partition_controls()
    families = return_family_controls(residues)
    examples = all_even_and_failure_controls()
    finite_parity_oracle()
    density = density_controls(residues)
    common_leftovers = common_leftover_controls()
    inputs = [HERE / "POST_EXIT_RETURN_CYLINDERS.md", Path(__file__).resolve()]
    fragment = HERE / "report_fragment.tex"
    if fragment.exists():
        inputs.append(fragment)
    inputs.append(ROOT / "research_directions/sufficient-set-mergers-2026-12-08/expanding/EXPANDING_RETURN_CYLINDERS.md")
    receipt = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "proof_scope": {
            "uniform_in_h_and_N_at_least_3": True,
            "whole_progression_coefficient_checks": True,
            "each_exit_has_nonempty_descending_refinement": True,
            "all_lifts_of_any_exit_covered": False,
            "direct_ancestor_rule": False,
            "bounded_merger_obstruction_applies_only_at_or_after_exit": True,
            "earlier_mergers_or_growing_words_excluded": False,
            "collatz_proved": False,
        },
        "checked_return_families": families,
        "exit_corrections": residues,
        "examples": examples,
        "density": density,
        "common_leftover_controls": common_leftovers,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in inputs},
    }
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "assertions": receipt["assertions"],
                      "whole_progression_families": len(families), "exit_words": len(residues),
                      "bindings": len(inputs)}, indent=2))


if __name__ == "__main__":
    main()
