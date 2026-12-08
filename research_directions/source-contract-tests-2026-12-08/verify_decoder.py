#!/usr/bin/env python3
"""Exact finite controls for FINITE_DECODER_OBSTRUCTION.md.

The enormous ordinary residual sources are evaluated only modulo the exact
power of two required by a finite word.  The proof of the infinite claims
is in the note, not in these finite checks.  By default this script prints
its receipt; --output writes the specified new-component receipt.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from verify_contract import (
    PREFIX, PREFIX_LENGTH, PREFIX_TOTAL, PREFIX_NUMERATOR,
    certified_prefix_endpoint_mod, modular_actual_prefix,
    residual_source_mod,
)


ROOT = Path(__file__).resolve().parent
CHECKS: Counter[str] = Counter()


def check(condition: bool, label: str) -> None:
    if not condition:
        raise AssertionError(label)
    CHECKS[label] += 1


def v2(value: int) -> int:
    value = abs(value)
    if value == 0:
        raise ValueError("zero has no finite valuation")
    return (value & -value).bit_length() - 1


def numerator(word: tuple[int, ...]) -> int:
    cumulative, result = 0, 0
    for exponent in word:
        if exponent < 1:
            raise ValueError("positive valuations required")
        result = 3 * result + (1 << cumulative)
        cumulative += exponent
    return result


def pair_word(pattern: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(value for bit in pattern for value in ((1, 2) if bit == 0 else (2, 1)))


def h_mod(j: int, bits: int) -> int:
    if bits == 0:
        return 0
    x = certified_prefix_endpoint_mod(j, bits + 1)
    return ((x + 5) >> 1) % (1 << bits)


def source_mod_nested_nine(j: int, bits: int) -> int:
    """Independent source formula using 27*9**(9**u), not powers of 3."""
    u = 2 + (j << 53)
    outer_modulus = 1 << (bits + 7)
    inner_modulus = 1 << (bits + 4)  # order of 9 modulo outer_modulus
    inner = pow(9, u, inner_modulus)
    value = (27 * pow(9, inner, outer_modulus) + 13) % outer_modulus
    check(value % 128 == 0, "independent_normalization")
    return value >> 7


def eta_closed(pattern: tuple[int, ...]) -> int:
    q, modulus = len(pattern), 1 << (3 * len(pattern))
    value = sum(bit * 9 ** (q - 1 - i) * 8**i for i, bit in enumerate(pattern))
    return -pow(9**q, -1, modulus) * value % modulus


def eta_reverse(pattern: tuple[int, ...]) -> int:
    value, modulus = 0, 1
    for bit in reversed(pattern):
        modulus *= 8
        value = (8 * value - bit) * pow(9, -1, modulus) % modulus
    return value


def inverse_h(target: int, bits: int) -> int:
    j = 0
    for depth in range(bits):
        modulus = 1 << (depth + 1)
        if h_mod(j, depth + 1) != target % modulus:
            j += 1 << depth
        check(h_mod(j, depth + 1) == target % modulus, "inverse_bit_lift")
    return j


def local_pattern(j: int, q: int) -> tuple[int, ...] | None:
    value = h_mod(j, 3 * q)
    bits = 3 * q
    result = []
    for _ in range(q):
        bit = (-9 * value) % 8
        if bit not in (0, 1):
            return None
        result.append(bit)
        check((9 * value + bit) % 8 == 0, "pair_division")
        bits -= 3
        value = ((9 * value + bit) // 8) % (1 << bits)
    return tuple(result)


def source_controls() -> dict:
    js = [0, 1, 2, 3, 7, 8, 31, 127, 65535, (1 << 40) + 3]
    depths = [1, 2, 3, 16, 52, 53, 64, 128, 512]
    for j in js:
        for bits in depths:
            check(residual_source_mod(j, bits) == source_mod_nested_nine(j, bits),
                  "two_independent_modular_source_formulas")
    L = 2 * 3**4 + 1
    z = (3 ** (L + 2) + 13) // 128
    x = z
    for exponent in PREFIX:
        value = 3 * x + 1
        check(v2(value) == exponent, "exact_r4_prefix_valuation")
        x = value >> exponent
    check(numerator(PREFIX) == PREFIX_NUMERATOR, "independent_prefix_numerator")
    for bits in depths + [1024]:
        check(residual_source_mod(0, bits) == z % (1 << bits), "exact_r4_source_residue")
        check(certified_prefix_endpoint_mod(0, bits) == x % (1 << bits),
              "exact_r4_prefix_endpoint_residue")
        check(h_mod(0, bits) == ((x + 5) // 2) % (1 << bits), "exact_r4_h_residue")
    return {"parameters_j": js, "source_bit_depths": depths,
            "full_source_crosscheck_r": 4}


def exhaustive_cylinders() -> tuple[dict, dict[tuple[int, ...], int]]:
    exhaustive_rows = []
    classes: dict[tuple[int, ...], int] = {}
    for q in range(1, 5):
        bits, modulus = 3 * q, 1 << (3 * q)
        images = [h_mod(j, bits) for j in range(modulus)]
        check(len(set(images)) == modulus, "complete_h_permutation")
        # Every basis-bit change, at every residue for which no wrap occurs.
        for j in range(modulus):
            for depth in range(bits):
                k = j + (1 << depth)
                if k < modulus:
                    check(v2(images[k] - images[j]) == depth, "finite_isometry_bit_changes")
        accepted: dict[tuple[int, ...], int] = {}
        for j in range(modulus):
            pattern = local_pattern(j, q)
            if pattern is not None:
                check(pattern not in accepted, "one_cylinder_per_pattern")
                accepted[pattern] = j
        check(len(accepted) == 1 << q, "exact_slot_density_count")
        check(set(accepted) == set(product((0, 1), repeat=q)), "all_binary_patterns_occur")
        for pattern, j in accepted.items():
            classes[pattern] = j
            check(images[j] == eta_closed(pattern), "pattern_target_class")
        digest = sha256(json.dumps(images, separators=(",", ":")).encode()).hexdigest()
        exhaustive_rows.append({"q": q, "j_residues": modulus,
                                "accepted_residues": len(accepted),
                                "relative_density": f"1/{4**q}",
                                "permutation_sha256": digest})

    pattern_rows = []
    for q in range(1, 6):
        for pattern in product((0, 1), repeat=q):
            target = eta_closed(pattern)
            check(target == eta_reverse(pattern), "closed_and_reverse_target")
            j = inverse_h(target, 3 * q)
            check(local_pattern(j, q) == pattern, "inverse_cylinder_local_decoding")
            if q <= 4:
                check(classes[pattern] == j, "enumeration_matches_inverse_lift")
            classes[pattern] = j
            bits = PREFIX_TOTAL + 3 * q + 1
            decoded = modular_actual_prefix(j, PREFIX_LENGTH + 2 * q, bits)
            expected = list(PREFIX + pair_word(pattern))
            check(decoded["valuations"] == expected, "cylinder_actual_valuation_replay")
            check(decoded["remaining_bits"] == 1, "terminal_oddness_bit_retained")
            check(decoded["final_residue"] == 1, "terminal_odd_source_class")
            pattern_rows.append({"q": q, "pattern": list(pattern), "j_residue": str(j),
                                 "j_modulus": str(1 << (3 * q)),
                                 "r_residue": str(4 + (j << 54)),
                                 "r_modulus": str(1 << (54 + 3 * q)),
                                 "h_residue": str(target), "source_bits": bits})
    return {"exhaustive_parameter_residues": exhaustive_rows,
            "all_patterns_through_q": 5, "pattern_cylinders": pattern_rows}, classes


def larger_cylinders() -> dict:
    records = []
    for q in (8, 16, 32, 64):
        patterns = [tuple(0 for _ in range(q)), tuple(1 for _ in range(q)),
                    tuple(i % 2 for i in range(q)), tuple((i * i + i // 3) % 2 for i in range(q))]
        for pattern in patterns:
            target = eta_closed(pattern)
            check(target == eta_reverse(pattern), "large_closed_and_reverse_target")
            j = inverse_h(target, 3 * q)
            check(local_pattern(j, q) == pattern, "large_local_decoding")
            decoded = modular_actual_prefix(j, PREFIX_LENGTH + 2 * q,
                                            PREFIX_TOTAL + 3 * q + 1)
            check(decoded["valuations"] == list(PREFIX + pair_word(pattern)),
                  "large_actual_valuation_replay")
            records.append({"q": q, "pattern": list(pattern), "j_residue": str(j),
                            "r_residue": str(4 + (j << 54)),
                            "modulus_exponent_for_j": 3 * q,
                            "modulus_exponent_for_r": 54 + 3 * q})
    return {"selected_q_values": [8, 16, 32, 64], "cylinders": records}


def full_decoder(source: int, prefix: tuple[int, ...], q: int,
                 tail: tuple[int, ...], endpoint: int) -> dict:
    if endpoint % 2 != 1:
        raise ValueError("odd endpoint required")
    p, t, ell, v = len(prefix), sum(prefix), len(tail), sum(tail)
    n, M = p + 2 * q + ell, 3 * q + v
    s = t + M
    base = prefix + (1, 2) * q + tail
    D = (1 << s) * endpoint - 3**n * source - numerator(base)
    check(D % (1 << (t + 1)) == 0, "full_decoder_initial_divisibility")
    theta = pow(3 ** (n - p - 2), -1, 1 << M) * (D >> (t + 1)) % (1 << M)
    initial = theta
    result = []
    for i in range(q):
        bit = theta % 8
        if bit not in (0, 1):
            return {"theta0": initial, "pattern": None, "first_rejection": i,
                    "bits": M - 3 * i}
        result.append(bit)
        theta = (9 * (theta - bit) // 8) % (1 << (M - 3 * i - 3))
    return {"theta0": initial, "pattern": tuple(result), "remainder": theta,
            "remaining_bits": v, "terminal_pass": theta == 0}


def suffix_controls(classes: dict[tuple[int, ...], int]) -> dict:
    tails = [(), (1,), (2,), (6,), (1, 2), (2, 1), (4, 1, 3), (2, 5, 1, 6)]
    endpoints = [1, 3, 17, (1 << 127) + 1]
    counts = Counter()
    for q in range(1, 5):
        js = sorted(set(range(8)) | {j for pattern, j in classes.items() if len(pattern) == q})
        for j in js:
            local = local_pattern(j, q)
            for tail in tails:
                v, ell = sum(tail), len(tail)
                M = 3 * q + v
                s = PREFIX_TOTAL + M
                source = residual_source_mod(j, s + 1)
                theta_values = []
                for endpoint in endpoints:
                    decoded = full_decoder(source, PREFIX, q, tail, endpoint)
                    theta_values.append(decoded["theta0"])
                    check(decoded["theta0"] % (1 << (3 * q)) == -9 * h_mod(j, 3 * q) % (1 << (3 * q)),
                          "full_decoder_local_coordinate")
                    check(decoded["pattern"] == local, "tail_independent_local_pattern")
                    counts["full_decoder_instances"] += 1
                    if local is None:
                        counts["local_rejections"] += 1
                        continue
                    actual_slots = PREFIX + pair_word(local)
                    value = 3 ** len(actual_slots) * source + numerator(actual_slots)
                    check(value % (1 << (PREFIX_TOTAL + 3 * q)) == 0, "actual_slot_endpoint_division")
                    xq = (value >> (PREFIX_TOTAL + 3 * q)) % (1 << (v + 1))
                    check(xq % 2 == 1, "actual_slot_endpoint_odd")
                    tail_num = (1 << v) * endpoint - 3**ell * xq - numerator(tail)
                    check(tail_num % 2 == 0, "suffix_remainder_halving")
                    expected = 9 * pow(3**ell, -1, 1 << v) * (tail_num // 2) % (1 << v)
                    check(decoded["remainder"] == expected, "exact_suffix_remainder")
                    full_word = actual_slots + tail
                    full_gap = (1 << s) * endpoint - 3 ** len(full_word) * source - numerator(full_word)
                    check(decoded["terminal_pass"] == (full_gap % (1 << (s + 1)) == 0),
                          "complete_terminal_odd_source_filter")
                    counts["terminal_passes" if decoded["terminal_pass"] else "terminal_rejections"] += 1
                    if not tail:
                        check(decoded["remaining_bits"] == 0 and decoded["terminal_pass"],
                              "empty_suffix_modulus_one")
                check(len(set(theta_values)) == 1, "all_odd_endpoints_same_full_congruence")
    # Deliberate integral-even endpoint: 11 -> 17 -> 13 through (1,2),
    # then a formal valuation 1 yields 20. It must fail terminal oddness.
    even = full_decoder(11, (), 1, (1,), 1)
    odd = full_decoder(11, (), 1, (3,), 1)
    check(even["pattern"] == (0,) and not even["terminal_pass"], "integral_even_terminal_rejected")
    check(odd["pattern"] == (0,) and odd["terminal_pass"], "exact_odd_terminal_accepted")
    check((3**3 * 11 + numerator((1, 2, 1))) % (1 << 4) == 0,
          "even_terminal_is_integral_control")
    check(counts["terminal_passes"] > 0 and counts["terminal_rejections"] > 0,
          "both_terminal_outcomes_exercised")
    return {"tails": [list(tail) for tail in tails], "odd_endpoints": [str(y) for y in endpoints],
            "counts": dict(counts), "includes_empty_suffix": True,
            "integral_even_endpoint_control": {"source": 11, "slot": [1, 2],
                                               "formal_tail": [1], "even_endpoint": 20}}


def guard_controls() -> dict:
    gamma = Fraction(3**181, 1 << 221)
    check(gamma > 24, "certified_prefix_coefficient_exceeds_24")
    check(3**181 > (1 << 221) * (1 << 50), "elementary_stronger_prefix_bound")
    tested = 0
    for q in range(1, 6):
        for pattern in product((0, 1), repeat=q):
            coefficient = gamma
            for a in pair_word(pattern):
                coefficient *= Fraction(3, 2)
                check(coefficient > 18, "intermediate_shortcut_coefficient_guard")
                for _ in range(a - 1):
                    coefficient /= 2
                    check(coefficient > 18, "intermediate_shortcut_coefficient_guard")
            check(coefficient == gamma * Fraction(9, 8)**q, "completed_pair_coefficient")
            tested += 1
    return {"minimum_initial_coefficient": {"numerator": str(gamma.numerator),
                                            "denominator": str(gamma.denominator)},
            "all_patterns_through_q": 5, "pattern_controls": tested,
            "proved_uniform_lower_bound_in_slots": "strictly greater than 18"}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    source = source_controls()
    cylinders, classes = exhaustive_cylinders()
    larger = larger_cylinders()
    suffixes = suffix_controls(classes)
    guards = guard_controls()
    receipt = {
        "status": "passed",
        "purpose": "Finite exact controls for the proved finite-decoder obstruction, not a uniform descent test",
        "driver_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_helper_sha256": sha256((ROOT / "verify_contract.py").read_bytes()).hexdigest(),
        "proof_sha256": sha256((ROOT / "FINITE_DECODER_OBSTRUCTION.md").read_bytes()).hexdigest(),
        "assertions": dict(CHECKS), "assertion_count": sum(CHECKS.values()),
        "source_controls": source, "cylinder_controls": cylinders,
        "larger_pattern_controls": larger, "suffix_controls": suffixes,
        "guard_controls": guards,
        "limitations": [
            "Only modular residues of enormous ordinary sources were evaluated outside the exact r=4 control.",
            "All residue classes were enumerated only for q<=4; all binary patterns only for q<=5.",
            "The infinite cylinder and guard statements rely on the accompanying algebraic proofs.",
            "No full fixed-horizon survivor, carry exclusion, crossing bound, convergence result, or Lean replay is claimed.",
        ],
    }
    encoded = json.dumps(receipt, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
        print(json.dumps({"status": "passed", "assertions": receipt["assertion_count"],
                          "output": str(args.output), "terminal_counts": suffixes["counts"]}))
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
