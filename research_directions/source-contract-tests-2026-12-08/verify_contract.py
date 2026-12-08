#!/usr/bin/env python3
"""Exact finite controls for the prescribed-source aggregate-loss contract.

This driver preserves every historical artifact.  It prints a new receipt by
default; --output writes only the explicitly requested new receipt.  Its finite
controls do not prove the contract uniformly on the parameter progression.

The modular helpers evaluate true members r=4+2**54*j of that progression
without constructing their astronomically large full residual sources.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path


PREFIX = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
PREFIX_LENGTH = 16
PREFIX_TOTAL = 51
CHECKS: Counter[str] = Counter()


def check(condition: bool, label: str) -> None:
    if not condition:
        raise AssertionError(label)
    CHECKS[label] += 1


def v2(value: int) -> int:
    if value <= 0:
        raise ValueError("v2 requires a positive integer")
    return (value & -value).bit_length() - 1


def positions(word: tuple[int, ...] | list[int]) -> list[int]:
    result = [0]
    for exponent in word:
        if exponent < 1:
            raise ValueError("valuations must be positive")
        result.append(result[-1] + exponent)
    return result


def numerator_from_positions(cumulative: list[int]) -> int:
    result = 0
    for value in cumulative[:-1]:
        result = 3 * result + (1 << value)
    return result


PREFIX_NUMERATOR = numerator_from_positions(positions(PREFIX))


def residual_source_mod(j: int, bits: int) -> int:
    """Return z_j modulo 2**bits for r_j=4+2**54*j, b=1.

    Here z_j=(3**(2*3**r_j+3)+13)/128.  Computing its residue
    needs the numerator modulo 2**(bits+7).  The order of 3 modulo
    that power of two is 2**(bits+5), so the inner exponent can be
    reduced before the outer modular exponentiation.
    """
    if j < 0 or bits < 1:
        raise ValueError("j must be nonnegative and bits positive")
    r = 4 + (j << 54)
    modulus = 1 << (bits + 7)
    exponent_modulus = 1 << (bits + 5)
    exponent = (2 * pow(3, r, exponent_modulus) + 3) % exponent_modulus
    residual_numerator = (pow(3, exponent, modulus) + 13) % modulus
    if residual_numerator % 128:
        raise AssertionError("progression normalization is not integral")
    result = residual_numerator >> 7
    if result % 2 != 1:
        raise AssertionError("progression normalization b=1 failed")
    return result


def certified_prefix_endpoint_mod(j: int, bits: int) -> int:
    """Return the certified sixteen-step odd endpoint x_j modulo 2**bits."""
    if bits < 1:
        raise ValueError("bits must be positive")
    source = residual_source_mod(j, bits + PREFIX_TOTAL)
    value = 3**PREFIX_LENGTH * source + PREFIX_NUMERATOR
    if value % (1 << PREFIX_TOTAL):
        raise AssertionError("certified prefix numerator is not divisible")
    endpoint = (value >> PREFIX_TOTAL) % (1 << bits)
    if endpoint % 2 != 1:
        raise AssertionError("certified prefix endpoint is not odd")
    return endpoint


def prefix_from_residue(source: int, bits: int, count: int) -> dict:
    """Decode exact valuations only while enough source bits are known.

    A zero transformed residue is an explicit precision failure, not an
    arbitrarily large valuation and not a certificate of termination.
    """
    if bits < 1 or count < 0 or source % 2 != 1:
        raise ValueError("positive precision, nonnegative count, odd source required")
    current = source % (1 << bits)
    remaining = bits
    word: list[int] = []
    cumulative = [0]
    for _ in range(count):
        value = (3 * current + 1) % (1 << remaining)
        if not value:
            raise ValueError("insufficient source precision for the next valuation")
        exponent = v2(value)
        word.append(exponent)
        cumulative.append(cumulative[-1] + exponent)
        remaining -= exponent
        current = value >> exponent
        if current % 2 != 1 or remaining < 1:
            raise AssertionError("terminal oddness bit was lost")
    return {
        "valuations": word,
        "cumulative": cumulative,
        "final_residue": current,
        "remaining_bits": remaining,
        "source_bits": bits,
    }


def modular_actual_prefix(j: int, count: int, source_bits: int = 256) -> dict:
    """Decode a bounded exact prefix of the actual progression source."""
    return prefix_from_residue(residual_source_mod(j, source_bits), source_bits, count)


def sharp_upper_positions(prefix: list[int], barriers: list[int]) -> list[int]:
    """Sharp upper completion at the critical total U_n, with no suffix.

    Prefix includes S_0.  Only cuts strictly before n are accepted: at n,
    the terminal total itself would also need to be fixed and checked.
    """
    n, q = len(barriers) - 1, len(prefix) - 1
    if not 0 <= q < n or not prefix or prefix[0] != 0:
        raise ValueError("a prefix beginning at zero and ending before n is required")
    if any(b - a not in (1, 2) for a, b in zip(barriers, barriers[1:])):
        raise ValueError("barriers must have increments one or two")
    if any(b <= a for a, b in zip(prefix, prefix[1:])):
        raise ValueError("prefix positions must be strictly increasing")
    if any(value > barriers[i] for i, value in enumerate(prefix)):
        raise ValueError("prefix violates a cumulative barrier")
    # U_{i+1} >= U_i+1 also guarantees every remaining positive part.
    return prefix + barriers[q + 1 :]


def exact_fraction(value: Fraction) -> dict[str, str]:
    """Exact value and a directed twelve-place enclosure, never a float."""
    scale = 10**12
    lower = value.numerator * scale // value.denominator
    return {
        "numerator": str(value.numerator),
        "denominator": str(value.denominator),
        "scaled_floor_1e12": str(lower),
        "scaled_strict_upper_1e12": str(lower + 1),
    }


def compositions(total: int, parts: int):
    if parts == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - parts + 2):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def exhaustive_loss_controls() -> dict:
    """Independent direct enumeration checks extrema and all loss cut indices."""
    counts = Counter()
    for base_exponent in (2, 5):
        floor0 = (3**base_exponent).bit_length() - 1
        for initial_barrier in (0, 1, 2):
            shift = floor0 - initial_barrier
            for n in range(2, 7):
                barriers = [(3 ** (base_exponent + i)).bit_length() - 1 - shift
                            for i in range(n + 1)]
                s = barriers[-1]
                feasible = []
                for word in compositions(s, n):
                    cumulative = positions(word)
                    if all(value <= barriers[i] for i, value in enumerate(cumulative)):
                        feasible.append(cumulative)
                for p in range(n):
                    by_prefix: dict[tuple[int, ...], list[list[int]]] = {}
                    for cumulative in feasible:
                        by_prefix.setdefault(tuple(cumulative[: p + 1]), []).append(cumulative)
                    for prefix_tuple, matching in by_prefix.items():
                        prefix = list(prefix_tuple)
                        upper = numerator_from_positions(sharp_upper_positions(prefix, barriers))
                        check(upper == max(map(numerator_from_positions, matching)),
                              "enumerated_sharp_upper")
                        counts["prefix_classes"] += 1
                        for q in range(p, n):
                            # Sample each distinct extended prefix exactly once.
                            extended = {tuple(row[: q + 1]) for row in matching}
                            for row_tuple in extended:
                                row = list(row_tuple)
                                refined = numerator_from_positions(sharp_upper_positions(row, barriers))
                                loss = sum(3 ** (n - 1 - i) *
                                           ((1 << barriers[i]) - (1 << row[i]))
                                           for i in range(p + 1, q + 1))
                                check(upper - refined == loss, "exact_loss_and_cut_indices")
                                counts["loss_identities"] += 1
                counts["barrier_classes"] += 1
                counts["feasible_words"] += len(feasible)
    try:
        sharp_upper_positions([0, 4], [1, 2, 4])
    except ValueError:
        check(True, "infeasible_prefix_rejected")
    else:
        raise AssertionError("invalid prefix accepted")
    return dict(counts)


def r4_contract() -> dict:
    r, p, t, k = 4, PREFIX_LENGTH, PREFIX_TOTAL, 9
    L = 2 * 3**r + 1
    target = (1 << L) - 1
    source = (3 ** (L + 2) + 13) // 128
    T0, n = L + 7, 17 * L // 8
    barriers = [(3 ** (L + 2 + i)).bit_length() - 1 - T0
                for i in range(n + 1)]
    s, m = barriers[n], n - p
    q = p + 3 * m // 4
    word, cumulative, states = [], [0], [source]
    for _ in range(n):
        transformed = 3 * states[-1] + 1
        exponent = v2(transformed)
        word.append(exponent)
        cumulative.append(cumulative[-1] + exponent)
        states.append(transformed >> exponent)
    check(tuple(word[:p]) == PREFIX and cumulative[p] == t, "r4_certified_prefix")
    check(source == residual_source_mod(0, source.bit_length() + 1),
          "r4_modular_source_equals_full_source")
    check(source % 2 == 1 and 128 * source == 3 ** (L + 2) + 13,
          "r4_source_normalization")
    check(all(cumulative[i] <= barriers[i] for i in range(p + 1)),
          "r4_initial_prefix_feasible")
    # Verify the original N-to-z canonical shortcut segment separately.
    current, canonical_odds = target, 0
    for _ in range(T0):
        if current % 2:
            current = (3 * current + 1) // 2
            canonical_odds += 1
        else:
            current //= 2
        check(current >= target, "r4_canonical_original_target_guard")
    check(current == source and canonical_odds == L + 2, "r4_canonical_endpoint_and_clock")

    upper_positions = sharp_upper_positions(cumulative[:p + 1], barriers)
    upper_tail = [value - t for value in upper_positions[p:]]
    upper_tail_numerator = numerator_from_positions(upper_tail)
    lam = Fraction(3**m, 1 << (s - t))
    gamma = Fraction(3 ** (L + n + 2), 1 << (T0 + s))
    A = Fraction(upper_tail_numerator, 1 << (s - t))
    a, c = 1 + lam, gamma * Fraction(7 * k - 1, 3)
    W = A - c - a
    threshold = c + 2 * W / 3
    check(1 < gamma < 2 and W > 0 and m >= 7*k + 1 and s-t-m >= 4*k,
          "r4_declared_band_feasibility")
    check(n <= 3*L - 2 and gamma / lam > 24 and lam < Fraction(1, 12),
          "r4_guard_horizon_prefix_coefficient_and_lambda")

    first_failure = next(i for i in range(p + 1, n + 1)
                         if cumulative[i] > barriers[i])
    first_odd_descent = next(i for i, state in enumerate(states) if state < target)
    check(first_failure == first_odd_descent == 216 and first_failure <= q,
          "r4_contract_infeasibility_branch")
    check(cumulative[first_failure] == 435 and barriers[first_failure] == 433,
          "r4_first_barrier_failure_values")
    loss_numerator = 0
    for i in range(p + 1, first_failure):
        loss_numerator += 3 ** (n - 1 - i) * (
            (1 << barriers[i]) - (1 << cumulative[i]))
    loss_before_failure = Fraction(loss_numerator, 1 << s)
    check(loss_before_failure < threshold, "r4_no_loss_success_before_infeasibility")

    cap_numerator = minimal_contribution = 0
    first_possible_cut = None
    cap_at_q = maximum_at_q = previous_maximum = None
    for cut in range(p + 1, n):
        weight = 3 ** (n - 1 - cut)
        cap_numerator += weight * (1 << barriers[cut])
        minimal_contribution += weight * (1 << (t + cut - p))
        maximum = Fraction(cap_numerator - minimal_contribution, 1 << s)
        if maximum > threshold and first_possible_cut is None:
            first_possible_cut = cut
        if cut == q - 1:
            previous_maximum = maximum
        if cut == q:
            cap_at_q = Fraction(cap_numerator, 1 << s)
            maximum_at_q = maximum
    check(first_possible_cut == q == 263, "r4_first_formally_possible_loss_cut")
    check(previous_maximum <= threshold < maximum_at_q < cap_at_q,
          "r4_sharp_cap_threshold_sandwich")
    # Positive and negative controls are formal words, not actual z words.
    minimum_prefix = cumulative[:p + 1] + [t + i - p for i in range(p + 1, q + 1)]
    maximum_prefix = cumulative[:p + 1] + barriers[p + 1:q + 1]
    old_upper = numerator_from_positions(upper_positions)
    minimum_refined = numerator_from_positions(sharp_upper_positions(minimum_prefix, barriers))
    maximum_refined = numerator_from_positions(sharp_upper_positions(maximum_prefix, barriers))
    check(Fraction(old_upper-minimum_refined, 1 << s) == maximum_at_q,
          "formal_minimal_positions_attain_maximum_loss")
    check(old_upper == maximum_refined, "formal_barrier_following_prefix_has_zero_loss")

    # This finite check keeps the first-crossing clock measured from N.
    current, odd_count, shortcut_time = target, 0, 0
    first_crossing = first_descent = None
    while first_crossing is None or first_descent is None:
        if current % 2:
            current = (3 * current + 1) // 2
            odd_count += 1
        else:
            current //= 2
        shortcut_time += 1
        if first_crossing is None and 3**odd_count < (1 << shortcut_time):
            first_crossing = (shortcut_time, odd_count)
        if first_descent is None and current < target:
            first_descent = (shortcut_time, odd_count)
        if shortcut_time > T0 + cumulative[first_failure]:
            raise AssertionError("first crossing/descent was not reached")
    safe_budget = 1 << ((10*L - 133)//143)
    check(first_crossing == first_descent == (604, 381), "r4_original_first_crossing_and_descent")
    check(first_crossing[1] <= safe_budget and
          (1 << 133) * safe_budget**143 <= (3*target)**10,
          "r4_safe_budget_guard")
    return {
        "r": r, "j": 0, "L": L, "original_target": str(target),
        "normalized_source": str(source), "canonical_shortcut_time": T0,
        "canonical_odd_count": canonical_odds,
        "n": n, "critical_total": s, "p": p, "t": t, "k": k, "q": q,
        "m": m, "prefix": list(PREFIX),
        "Gamma": exact_fraction(gamma), "Lambda": exact_fraction(lam),
        "A": exact_fraction(A), "a": exact_fraction(a), "c": exact_fraction(c),
        "W": exact_fraction(W), "threshold": exact_fraction(threshold),
        "first_infeasible_odd_index": first_failure,
        "first_infeasible_total": cumulative[first_failure],
        "first_infeasible_barrier": barriers[first_failure],
        "loss_before_first_infeasibility": exact_fraction(loss_before_failure),
        "contract_branch": "actual-prefix infeasibility before the declared cut",
        "first_cut_with_formally_possible_strict_loss": first_possible_cut,
        "sharp_maximum_formal_loss_at_q_minus_one": exact_fraction(previous_maximum),
        "sharp_maximum_formal_loss_at_q": exact_fraction(maximum_at_q),
        "absolute_loss_cap_at_q": exact_fraction(cap_at_q),
        "absolute_cap_minus_threshold_at_q": exact_fraction(cap_at_q-threshold),
        "first_original_crossing": {"shortcut_time": first_crossing[0],
                                     "odd_count": first_crossing[1]},
        "first_original_descent": {"shortcut_time": first_descent[0],
                                    "odd_count": first_descent[1]},
        "safe_odd_count_budget": safe_budget,
        "scope": "one exact progression member; formal controls are not actual words",
    }


def modular_progression_controls() -> dict:
    source0 = (3**165 + 13)//128
    x0 = (3**PREFIX_LENGTH * source0 + PREFIX_NUMERATOR) >> PREFIX_TOTAL
    for bits in (1, 2, 7, 16, 32, 51, 52, 64, 128, 256):
        check(residual_source_mod(0, bits) == source0 % (1 << bits),
              "modular_source_against_full_r4")
        check(certified_prefix_endpoint_mod(0, bits) == x0 % (1 << bits),
              "modular_endpoint_against_full_r4")
    samples = []
    for j in (0, 1, 2, 3, 7, (1 << 16)-1, (1 << 20)+1):
        data = modular_actual_prefix(j, 32, 256)
        higher = modular_actual_prefix(j, 32, 320)
        check(data["valuations"] == higher["valuations"], "modular_prefix_precision_agreement")
        check(tuple(data["valuations"][:PREFIX_LENGTH]) == PREFIX,
              "true_progression_certified_prefix")
        check(data["remaining_bits"] == 256-data["cumulative"][-1] >= 1,
              "modular_prefix_terminal_oddness_bit")
        prefix = modular_actual_prefix(j, PREFIX_LENGTH, 256)
        check(prefix["final_residue"] ==
              certified_prefix_endpoint_mod(j, prefix["remaining_bits"]),
              "modular_prefix_affine_endpoint_identity")
        samples.append({"j": str(j), "r": str(4+(j << 54)),
                        "source_precision_bits": 256,
                        "exact_valuations": data["valuations"],
                        "exact_total": data["cumulative"][-1],
                        "remaining_terminal_bits": data["remaining_bits"],
                        "full_growing_horizon_evaluated": j == 0})
    try:
        modular_actual_prefix(0, 1, 1)
    except ValueError:
        check(True, "insufficient_precision_is_rejected")
    else:
        raise AssertionError("insufficient precision silently accepted")
    return {
        "samples": samples,
        "scope": "exact bounded actual prefixes of genuine progression members; "
                 "no growing-horizon or uniform contract claim for j>0",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        help="write the new receipt here; otherwise print it")
    args = parser.parse_args()
    CHECKS.clear()
    result = {
        "status": "passed",
        "driver_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "proof_status": "exact finite controls; no new uniform crossing theorem; "
                        "no Lean replay or external peer review",
        "declared_progression": "r=4+2^54*j, j>=0, b=1",
        "r4_contract": r4_contract(),
        "modular_progression": modular_progression_controls(),
        "exhaustive_small_controls": exhaustive_loss_controls(),
        "checks": dict(sorted(CHECKS.items())),
        "total_checks": sum(CHECKS.values()),
    }
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output is not None:
        args.output.write_text(encoded)
        print(json.dumps({"status": result["status"],
                          "total_checks": result["total_checks"],
                          "output": str(args.output),
                          "first_formal_loss_cut": result["r4_contract"][
                              "first_cut_with_formally_possible_strict_loss"]}, indent=2))
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
