#!/usr/bin/env python3
"""Exact residual parameter inversion and guarded formal-near-word controls.

All arithmetic is integral or rational. No external packages, floating-point
logarithms, report edits, or claims of actual surviving deficient words occur.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


BASELINE = "c4fe56e9e301c65a839e419c111017dfa440881a"


def v2(value: int) -> int:
    value = abs(value)
    if not value:
        raise ValueError("v2(0) is not finite")
    return (value & -value).bit_length() - 1


def log9_mod(value: int, precision: int) -> int:
    """Solve 9**e=value mod 2**precision for e mod 2**(precision-3)."""
    if precision < 3 or value % 8 != 1:
        raise ValueError("precision >=3 and value=1 mod8 are required")
    modulus = 1 << precision
    value %= modulus
    exponent = 0
    current, power = 1, 9 % modulus
    for bit in range(precision - 3):
        if ((current - value) >> (bit + 3)) & 1:
            exponent |= 1 << bit
            current = current * power % modulus
        power = power * power % modulus
    assert pow(9, exponent, modulus) == value
    return exponent


def checkpoint_mod(parameter: int, precision: int, epsilon: int) -> int:
    """The baseline checkpoint map, evaluated without constructing L."""
    if precision == 0:
        return 0
    a, c = (3, 29) if epsilon else (1, 13)
    modulus = 1 << (precision + 6)
    exponent_modulus = 1 << (precision + 3)
    exponent = a * pow(9, parameter, exponent_modulus) % exponent_modulus
    numerator = (27 * pow(9, exponent, modulus) + c) % modulus
    assert numerator % 64 == 0
    return numerator // 64


def inverse_checkpoint(residue: int, precision: int, epsilon: int) -> int:
    """Explicit two-logarithm inverse of the baseline checkpoint map."""
    if precision == 0:
        return 0
    a, c = (3, 29) if epsilon else (1, 13)
    modulus = 1 << (precision + 6)
    first_unit = (64 * residue - c) * pow(27, -1, modulus) % modulus
    exponent = log9_mod(first_unit, precision + 6)
    second_modulus = 1 << (precision + 3)
    second_unit = exponent * pow(a, -1, second_modulus) % second_modulus
    assert second_unit % 8 == 1
    parameter = log9_mod(second_unit, precision + 3)
    assert checkpoint_mod(parameter, precision, epsilon) == residue % (1 << precision)
    return parameter


def inverse_by_bits(residue: int, precision: int, epsilon: int) -> int:
    """Independent baseline-style value-bit lift."""
    parameter = 0
    for bit in range(precision):
        difference = checkpoint_mod(parameter, bit + 1, epsilon) - residue
        parameter += ((difference >> bit) & 1) << bit
    return parameter


def numerator_and_sums(word: tuple[int, ...] | list[int]) -> tuple[int, list[int]]:
    numerator, sums = 0, [0]
    for letter in word:
        assert letter >= 1
        numerator = 3 * numerator + (1 << sums[-1])
        sums.append(sums[-1] + letter)
    return numerator, sums


def source_representative(word: tuple[int, ...] | list[int]) -> int:
    numerator, sums = numerator_and_sums(word)
    modulus = 1 << (sums[-1] + 1)
    return ((1 << sums[-1]) - numerator) * pow(3 ** len(word), -1, modulus) % modulus


def parameter_representative(word: tuple[int, ...] | list[int], b: int, epsilon: int) -> int:
    total = sum(word)
    return inverse_checkpoint((1 << b) * source_representative(word), b + total + 1, epsilon)


def compositions(total: int, length: int):
    if length == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - length + 2):
        for rest in compositions(total - first, length - 1):
            yield (first,) + rest


def actual_prefix(source: int, length: int) -> tuple[list[int], list[int], list[int]]:
    word, states, sums = [], [source], [0]
    for _ in range(length):
        value = 3 * states[-1] + 1
        letter = v2(value)
        word.append(letter)
        states.append(value >> letter)
        sums.append(sums[-1] + letter)
    return word, states, sums


def residual_data(r: int) -> dict:
    L = 2 * 3 ** r + 1
    N = (1 << L) - 1
    c = 29 if r & 1 else 13
    H = (3 ** (L + 2) + c) // 64
    b = v2(H)
    z = H >> b
    n = 17 * L // 8
    T0 = L + 6 + b
    power = 3 ** (L + 2)
    U = []
    for _ in range(n + 1):
        U.append(power.bit_length() - 1 - T0)
        power *= 3
    s = U[n]
    maximum_word = [U[1]] + [U[i] - U[i - 1] for i in range(2, n + 1)]
    Bmax, _ = numerator_and_sums(maximum_word)
    linear_numerator = 3 ** n * z
    denominator = 1 << s
    Ystar = 2 * ((linear_numerator // denominator + 1) // 2) + 1
    delta_numerator = Ystar * denominator - linear_numerator
    Jmax = (Bmax - delta_numerator) // (2 * denominator)
    return dict(r=r, L=L, N=N, c=c, H=H, b=b, z=z, n=n, T0=T0, U=U,
                s=s, Bmax=Bmax, linear_numerator=linear_numerator,
                denominator=denominator, Ystar=Ystar, Jmax=Jmax)


def middle_extrema(prefix_sums: list[int], suffix: tuple[int, ...], U: list[int],
                   n: int, total: int) -> tuple[list[int], list[int]]:
    """Extremal cumulative sums with both end words fixed."""
    p, k = len(prefix_sums) - 1, len(suffix)
    m, sigma, t = n - k, total - sum(suffix), prefix_sums[-1]
    assert m > p and sigma - t >= m - p and sigma <= U[m]
    low = prefix_sums[:] + [t + i - p for i in range(p + 1, m)] + [sigma]
    high = prefix_sums[:] + [min(U[i], sigma - m + i) for i in range(p + 1, m + 1)]
    for letter in suffix:
        low.append(low[-1] + letter)
        high.append(high[-1] + letter)
    for sequence in (low, high):
        assert len(sequence) == n + 1 and sequence[-1] == total
        assert all(sequence[i] >= sequence[i - 1] + 1 for i in range(1, n + 1))
        assert all(sequence[i] <= U[i] for i in range(1, n + 1))
    return low, high


def word_from_sums(sums: list[int]) -> list[int]:
    return [sums[i] - sums[i - 1] for i in range(1, len(sums))]


def interpolate_above(prefix_sums: list[int], suffix: tuple[int, ...], U: list[int],
                      n: int, total: int, target_B: int) -> dict:
    low, current = middle_extrema(prefix_sums, suffix, U, n, total)
    lower_B = numerator_and_sums(word_from_sums(low))[0]
    B = numerator_and_sums(word_from_sums(current))[0]
    upper_B = B
    assert lower_B <= target_B <= upper_B
    p, m, t = len(prefix_sums) - 1, n - len(suffix), prefix_sums[-1]
    steps, stop = 0, None
    if B != target_B:
        for i in range(p + 1, m):
            while current[i] > t + i - p:
                decrement = 3 ** (n - 1 - i) * (1 << (current[i] - 1))
                if B - decrement < target_B:
                    stop = dict(index=i, S_i=current[i], next_decrement=str(decrement))
                    break
                current[i] -= 1
                B -= decrement
                steps += 1
                if B == target_B:
                    break
            if stop is not None or B == target_B:
                break
    word = word_from_sums(current)
    assert numerator_and_sums(word)[0] == B
    return dict(word=word, sums=current, B=B, lower_B=lower_B, upper_B=upper_B,
                path_decrements=steps, stop=stop)


def rle(word: list[int]) -> list[list[int]]:
    result = []
    for letter in word:
        if result and result[-1][0] == letter:
            result[-1][1] += 1
        else:
            result.append([letter, 1])
    return result


class Checks:
    def __init__(self):
        self.counts = Counter()

    def check(self, group: str, condition: bool):
        if not condition:
            raise AssertionError(group)
        self.counts[group] += 1


def verify_witness(data: dict, p: int, suffix: tuple[int, ...], expected_J: int,
                   checks: Checks, name: str) -> dict:
    r, n, s, b = (data[key] for key in ("r", "n", "s", "b"))
    z, N, U = (data[key] for key in ("z", "N", "U"))
    prefix, prefix_states, prefix_sums = actual_prefix(z, p)
    C, suffix_sums = numerator_and_sums(suffix)
    k, v = len(suffix), suffix_sums[-1]
    modulus = 3 ** k
    J = ((C * pow(1 << v, -1, modulus) - data["Ystar"]) * pow(2, -1, modulus)) % modulus
    checks.check("witness_carry", J == expected_J and 0 <= J <= data["Jmax"])
    checks.check("witness_carry", modulus >= data["Jmax"] + 1)
    Y = data["Ystar"] + 2 * J
    target_B = Y * (1 << s) - data["linear_numerator"]
    result = interpolate_above(prefix_sums, suffix, U, n, s, target_B)
    word, sums, B = (result[key] for key in ("word", "sums", "B"))
    gap = B - target_B
    checks.check("witness_formal_gap", gap > 0)
    checks.check("witness_formal_gap", 3 * gap < (1 << s))
    checks.check("witness_formal_gap",
                 6 * gap * (1 << data["T0"]) < 3 ** (data["L"] + n + 2))
    checks.check("witness_formal_gap", gap % modulus == 0)
    checks.check("witness_source", word[:p] == prefix)
    checks.check("witness_source", word[-k:] == list(suffix))
    checks.check("witness_source", sum(word) == s == U[n])
    checks.check("witness_source", n == 17 * data["L"] // 8)
    checks.check("witness_source", s < 4 * data["L"] - b)
    checks.check("witness_source", (data["linear_numerator"] + B - (1 << s)) % (1 << (s + 1)) != 0)
    checks.check("witness_source", gap % (1 << (prefix_sums[-1] + 1)) == 0)

    # Original threshold and every formal odd checkpoint are checked directly.
    checks.check("witness_original_guards", z >= N and U[0] >= 0)
    checkpoint_numerator, partial_B, power_three = z, 0, 1
    for i, letter in enumerate(word, 1):
        partial_B = 3 * partial_B + (1 << sums[i - 1])
        power_three *= 3
        checkpoint_numerator = power_three * z + partial_B
        checks.check("witness_original_guards", checkpoint_numerator >= N * (1 << sums[i]))
        checks.check("witness_original_guards", sums[i] <= U[i])
    checks.check("witness_original_guards", min(prefix_states) >= N)
    checks.check("witness_global_cap", B <= data["Bmax"])

    # The local suffix is genuinely actual from its reconstructed odd source.
    backward_states = [Y]
    state = Y
    for letter in reversed(suffix):
        previous_numerator = (1 << letter) * state - 1
        checks.check("witness_backward_suffix", previous_numerator % 3 == 0)
        state = previous_numerator // 3
        checks.check("witness_backward_suffix", state > 0 and state & 1 == 1 and state >= N)
        backward_states.append(state)
    Z = state
    m, sigma = n - k, s - v
    required_prefix_offset_numerator = (1 << sigma) * Z - 3 ** m * z
    prefix_B = numerator_and_sums(word[:m])[0]
    minimum_prefix_sums, maximum_prefix_sums = middle_extrema(
        prefix_sums, suffix, U, n, s)
    minimum_prefix_B = numerator_and_sums(word_from_sums(minimum_prefix_sums)[:m])[0]
    maximum_prefix_B = numerator_and_sums(word_from_sums(maximum_prefix_sums)[:m])[0]
    checks.check("witness_conditioned_prefix_interval",
                 minimum_prefix_B <= required_prefix_offset_numerator <= maximum_prefix_B)
    checks.check("witness_conditioned_prefix_interval", 0 < required_prefix_offset_numerator < prefix_B)
    checks.check("witness_conditioned_prefix_interval",
                 gap == 3 ** k * (prefix_B - required_prefix_offset_numerator))

    # Explicit parameter inverse: all retained low bits are right, a higher bit is not.
    parameter = r // 2
    precision = b + s + 1
    residue = source_representative(word)
    inverse_class = inverse_checkpoint((1 << b) * residue, precision, r & 1)
    source_match = v2(gap)
    parameter_match = v2(inverse_class - parameter)
    checks.check("witness_parameter_inverse", inverse_class != parameter)
    checks.check("witness_parameter_inverse", parameter_match == b + source_match < precision)
    checks.check("witness_parameter_inverse", parameter_match >= b + prefix_sums[-1] + 1)
    checks.check("witness_parameter_inverse",
                 inverse_class % (1 << parameter_match) == parameter)
    checks.check("witness_parameter_inverse",
                 checkpoint_mod(inverse_class, precision, r & 1) == (1 << b) * residue)
    checks.check("witness_parameter_inverse", source_match == v2(residue - z))

    # Replay the known source far enough to establish that this is not an actual survivor.
    actual_word, actual_states, actual_sums = actual_prefix(z, n)
    first_descent = next(i for i, value in enumerate(actual_states) if value < N)
    first_mismatch = next(i for i, (a, aa) in enumerate(zip(word, actual_word), 1) if a != aa)
    checks.check("witness_actual_control", first_descent < n)
    checks.check("witness_actual_control", first_mismatch > p)
    scaled_gap = (10 ** 6 * gap) // (1 << s)
    return {
        "name": name, "r": r, "epsilon": r & 1, "ordinary_parameter_u": parameter,
        "L": data["L"], "b": b, "n": n, "s": s, "p": p,
        "prefix_total": prefix_sums[-1], "prefix_valuations": prefix,
        "suffix_valuations": list(suffix), "suffix_total": v, "suffix_length": k,
        "permitted_Jmax": data["Jmax"], "chosen_J": J,
        "endpoint_Y": str(Y), "backward_prefix_endpoint_Z": str(Z),
        "gap_numerator_over_2_to_s": str(gap), "gap_denominator_exponent": s,
        "gap_millionths_lower": scaled_gap, "gap_millionths_upper": scaled_gap + 1,
        "source_bits_matched_exactly": source_match,
        "parameter_bits_matched_exactly": parameter_match,
        "full_parameter_precision": precision,
        "full_parameter_representative_hex": hex(inverse_class),
        "full_parameter_representative_bitlength": inverse_class.bit_length(),
        "formal_word_rle": rle(word),
        "formal_word_sha256": sha256(json.dumps(word, separators=(",", ":")).encode()).hexdigest(),
        "interpolation_unit_decrements": result["path_decrements"],
        "interpolation_stop": result["stop"],
        "required_prefix_offset_numerator": str(required_prefix_offset_numerator),
        "prefix_minimum_offset_numerator": str(minimum_prefix_B),
        "prefix_maximum_offset_numerator": str(maximum_prefix_B),
        "actual_first_descent_odd_index": first_descent,
        "actual_first_descent_total": actual_sums[first_descent],
        "first_formal_actual_valuation_mismatch": first_mismatch,
        "status": "formal false positive; complete source filter fails",
    }


def verify() -> dict:
    checks = Checks()
    for precision in range(3, 13):
        for exponent in range(1 << (precision - 3)):
            unit = pow(9, exponent, 1 << precision)
            checks.check("finite_logarithm_inverse", log9_mod(unit, precision) == exponent)

    for epsilon in (0, 1):
        for precision in range(0, 10):
            for parameter in range(1 << precision):
                residue = checkpoint_mod(parameter, precision, epsilon)
                recovered = inverse_checkpoint(residue, precision, epsilon)
                checks.check("complete_checkpoint_inverse", recovered == parameter)
                if precision <= 6:
                    checks.check("independent_bit_inverse",
                                 recovered == inverse_by_bits(residue, precision, epsilon))
        for parameter in range(64):
            for precision in (16, 31, 64, 127):
                residue = checkpoint_mod(parameter, precision, epsilon)
                checks.check("long_checkpoint_inverse",
                             inverse_checkpoint(residue, precision, epsilon) == parameter % (1 << precision))
        for precision in (4, 8, 16, 32, 64, 128):
            maximal_parameter = (1 << precision) - 1
            small_residue = checkpoint_mod(maximal_parameter, precision, epsilon)
            checks.check("modular_inverse_height_countermodel",
                         0 < small_residue < (1 << precision) and small_residue & 1 == 1)
            checks.check("modular_inverse_height_countermodel",
                         inverse_checkpoint(small_residue, precision, epsilon) == maximal_parameter)

    for n in range(1, 5):
        for total in range(n, 10):
            for word in compositions(total, n):
                residue = source_representative(word)
                actual, _, _ = actual_prefix(residue, n)
                checks.check("odd_word_source_controls", actual == list(word))
                for epsilon, b in product((0, 1), range(4)):
                    precision = b + total + 1
                    parameter = parameter_representative(word, b, epsilon)
                    target = (1 << b) * residue
                    checks.check("normalized_word_parameter_cylinder",
                                 checkpoint_mod(parameter, precision, epsilon) == target)
                    for h in (1, total, total + 1):
                        depth = b + h
                        checks.check("parameter_projection",
                                     parameter % (1 << depth) == inverse_checkpoint(target, depth, epsilon))

    # Independent exhaustive enumeration of small feasible middle classes.
    L, T0 = 7, 13
    for n in range(3, 7):
        U = [(3 ** (L + i + 2)).bit_length() - 1 - T0 for i in range(n + 1)]
        for total in range(n, U[n] + 1):
            classes = defaultdict(list)
            for word in compositions(total, n):
                B, sums = numerator_and_sums(word)
                if all(sums[i] <= U[i] for i in range(1, n + 1)):
                    classes[(word[:1], word[-1:])].append((B, word))
            for (prefix, suffix), members in classes.items():
                prefix_sums = [0, prefix[0]]
                low, high = middle_extrema(prefix_sums, suffix, U, n, total)
                B_low = numerator_and_sums(word_from_sums(low))[0]
                B_high = numerator_and_sums(word_from_sums(high))[0]
                checks.check("exhaustive_fixed_end_extrema", B_low == min(row[0] for row in members))
                checks.check("exhaustive_fixed_end_extrema", B_high == max(row[0] for row in members))
                target = (B_low + B_high) // 2
                result = interpolate_above(prefix_sums, suffix, U, n, total, target)
                checks.check("exhaustive_coordinate_path",
                             tuple(result["word"]) in {row[1] for row in members})
                gap = result["B"] - target
                checks.check("exhaustive_coordinate_path", gap >= 0)
                if gap:
                    checks.check("exhaustive_coordinate_path",
                                 6 * gap * (1 << T0) < 3 ** (L + n + 2))

    examples = [
        (4, 16, (1, 3, 2, 1), 76),
        (4, 64, (1, 3, 1, 4), 71),
        (4, 163, (2, 5, 1, 2), 59),
        (5, 16, (1, 6, 2, 5, 4), 224),
        (5, 64, (1, 1, 6, 3, 2), 221),
        (5, 487, (1, 4, 2, 6, 5), 169),
    ]
    cached = {r: residual_data(r) for r in (4, 5)}
    for r, data in cached.items():
        suffix = (0, 1, 0, 0, 0, 1) if r & 1 else (0, 1, 0, 0, 1, 0)
        initial_word = (1,) * data["L"] + suffix
        state = data["N"]
        for bit in initial_word:
            checks.check("original_actual_initial_word", state & 1 == bit)
            state = (3 * state + 1) // 2 if bit else state // 2
            checks.check("original_actual_initial_word", state >= data["N"])
        checks.check("original_actual_initial_word", state == data["H"])
        for _ in range(data["b"]):
            checks.check("original_actual_normalization", state % 2 == 0)
            state //= 2
            checks.check("original_actual_normalization", state >= data["N"])
        checks.check("original_actual_normalization", state == data["z"] and state & 1 == 1)
    witnesses = []
    for r, requested_h, suffix, J in examples:
        data = cached[r]
        _, states, sums = actual_prefix(data["z"], data["n"])
        p = next(i for i, value in enumerate(sums) if value >= requested_h)
        checks.check("requested_prefix_height", states[p] >= data["N"])
        row = verify_witness(data, p, suffix, J, checks, f"r{r}_h{requested_h}_short_suffix")
        row["requested_source_precision"] = requested_h
        witnesses.append(row)
    witnesses.append(verify_witness(
        cached[4], 16, (2, 2, 4, 1, 1, 2, 3, 2, 2), 71, checks,
        "r4_J71_depth9_cross_branch"))

    return {
        "status": "passed", "baseline_commit": BASELINE,
        "scope": "Parameter/source precision equivalence and guarded FORMAL near-carry completions; no actual deficient survivor and no uniform exclusion.",
        "counts": dict(sorted(checks.counts.items())),
        "total_checks": sum(checks.counts.values()),
        "cross_branch_input": "residual-prefix-suffix/r4_J71_bridge_witness.json (r4,p16,total51,J71,depth9)",
        "witnesses": witnesses,
        "driver_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }


if __name__ == "__main__":
    receipt = verify()
    target = Path(__file__).with_name("receipt.json")
    target.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "total_checks": receipt["total_checks"],
                      "counts": receipt["counts"],
                      "witness_summary": [{key: row[key] for key in
                                           ("name", "p", "chosen_J", "suffix_length",
                                            "source_bits_matched_exactly", "parameter_bits_matched_exactly",
                                            "gap_millionths_lower", "gap_millionths_upper",
                                            "interpolation_unit_decrements")}
                                          for row in receipt["witnesses"]]}, indent=2))
