#!/usr/bin/env python3
"""Exact comparative trace of one actual source and a formal near-word.

Reads the archived J71 RLE witness from the repository. All calculations and
controls below are independent integer/Fraction calculations. No repository
files are modified. The JSON output records finite computations, not a proof
of a uniform Collatz statement.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess


PROVENANCE_BASELINE = "46d484dc99523c9af2bcb424ccb5f0e3d0482efb"
INPUT_RECEIPT_SHA256 = "9e7696fa37c729b185529f0add11af4f4a41a685a2122cd6a23f9904220fb22d"
INPUT_RECEIPT_PATH = Path("research_directions/residual-parameter-cylinders/receipt.json")
WITNESS_NAME = "r4_J71_depth9_cross_branch"


def find_repo() -> Path:
    """Locate the containing checkout; the last option supports the draft layout."""
    roots = [*Path(__file__).resolve().parents, Path.cwd(), *Path.cwd().parents]
    for root in roots:
        if (root / INPUT_RECEIPT_PATH).is_file():
            return root
    for root in roots:
        draft_baseline = root / "collatz-residual-carry-reconciliation"
        if (draft_baseline / INPUT_RECEIPT_PATH).is_file():
            return draft_baseline
    raise FileNotFoundError("Pass --repo with the Collatz repository checkout")


def v2(n: int) -> int:
    if not n:
        raise ValueError("v2(0) is not finite")
    n = abs(n)
    return (n & -n).bit_length() - 1


def v2q(q: Fraction) -> int:
    return v2(q.numerator) - v2(q.denominator)


def exact(q: Fraction | int) -> dict:
    q = Fraction(q)
    return {"numerator": str(q.numerator), "denominator": str(q.denominator)}


def enclosure(q: Fraction | int, places: int = 6) -> dict:
    q = Fraction(q)
    scale = 10 ** places
    lo = q.numerator * scale // q.denominator
    hi = -((-q.numerator * scale) // q.denominator)
    return {"places": places, "lower_scaled": str(lo), "upper_scaled": str(hi)}


class Checks:
    def __init__(self):
        self.counts = Counter()

    def check(self, name: str, condition: bool):
        if not condition:
            raise AssertionError(name)
        self.counts[name] += 1


def odd_trace(source: int, word: list[int]) -> list[dict]:
    X, B, S = Fraction(source), 0, 0
    out = [{"j": 0, "a": None, "S": S, "B": B, "X": X}]
    for j, a in enumerate(word, 1):
        B, S = 3 * B + (1 << S), S + a
        X = (3 * X + 1) / (1 << a)
        assert X == Fraction(3 ** j * source + B, 1 << S)
        out.append({"j": j, "a": a, "S": S, "B": B, "X": X})
    return out


def actual_word(source: int, length: int) -> list[int]:
    out, x = [], source
    for _ in range(length):
        a = v2(3 * x + 1)
        x = (3 * x + 1) >> a
        out.append(a)
    return out


def binary_word(word: list[int]) -> list[int]:
    return [e for a in word for e in [1] + [0] * (a - 1)]


def binary_trace(source: int, bits: list[int]) -> tuple[list[Fraction], int | None]:
    X = Fraction(source)
    out, first_wrong = [X], None
    for h, e in enumerate(bits):
        if first_wrong is None and (X.denominator != 1 or X.numerator % 2 != e):
            first_wrong = h
        X = ((3 * X + 1) if e else X) / 2
        out.append(X)
    return out, first_wrong


def source_representative(row: dict) -> int:
    j, S, B = (row[k] for k in ("j", "S", "B"))
    modulus = 1 << (S + 1)
    return ((1 << S) - B) * pow(3 ** j, -1, modulus) % modulus


def checkpoint_mod(parameter: int, precision: int, epsilon: int) -> int:
    """H_epsilon(u) modulo 2**precision, without constructing huge L."""
    if not precision:
        return 0
    a, c = (3, 29) if epsilon else (1, 13)
    modulus = 1 << (precision + 6)
    exponent = a * pow(9, parameter, 1 << (precision + 3)) % (1 << (precision + 3))
    numerator = (27 * pow(9, exponent, modulus) + c) % modulus
    assert numerator % 64 == 0
    return numerator // 64


def inverse_checkpoint_by_bits(residue: int, precision: int, epsilon: int) -> int:
    parameter = 0
    for bit in range(precision):
        if (checkpoint_mod(parameter, bit + 1, epsilon) - residue) >> bit & 1:
            parameter |= 1 << bit
    return parameter


def coordinate_row(row: dict, z: int, N: int, A: int, T0: int, U: list[int]) -> dict:
    j, S, B, X = (row[k] for k in ("j", "S", "B", "X"))
    Gamma = Fraction(3 ** (A + j), 1 << (T0 + S))
    rho = 1 / Gamma
    zeta = rho * X - N
    score = rho - zeta / N
    Q = Fraction(B, 3 ** j)
    F = Fraction(B, 1 << S)
    result = {
        "j": j, "a": row["a"], "tail_divisions_S": S,
        "original_shortcut_time": T0 + S, "barrier_U": U[j], "slack": U[j] - S,
        "value": exact(X), "value_over_N": enclosure(X / N),
        "coefficient_Gamma": enclosure(Gamma), "offset_F": exact(F),
        "offset_F_enclosure": enclosure(F), "floor_F_over_two": int(F // 2),
        "is_odd_integer": X.denominator == 1 and X.numerator % 2 == 1,
        "denominator_exponent": v2(X.denominator),
        "target_score": exact(score), "target_score_minus_one": enclosure(score - 1),
        "chronological_Q": exact(Q), "chronological_dyadic_precision": v2q(Q + z),
        "source_precision_required": S + 1,
        "complete_source_filter_passes": z % (1 << (S + 1)) == source_representative(row),
    }
    if result["is_odd_integer"] and j > 0:
        linear = Fraction(3 ** j * z, 1 << S)
        # The first odd integer strictly above the linear term.
        Ystar = 2 * ((linear // 1 + 1) // 2) + 1
        result["exact_integral_carry"] = int((X - Ystar) / 2)
        assert (X - Ystar) / 2 == F // 2
    return result


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path)
    ap.add_argument("--output", type=Path, default=Path(__file__).with_name("comparative_trace_receipt.json"))
    args = ap.parse_args()
    args.repo = args.repo or find_repo()
    checks = Checks()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=args.repo, text=True).strip()
    witness_path = args.repo / INPUT_RECEIPT_PATH
    witness_bytes = witness_path.read_bytes()
    checks.check("pinned_input", sha256(witness_bytes).hexdigest() == INPUT_RECEIPT_SHA256)
    witness = next(w for w in json.loads(witness_bytes)["witnesses"] if w["name"] == WITNESS_NAME)
    formal_word = [a for a, copies in witness["formal_word_rle"] for _ in range(copies)]

    r, L, c, A = 4, 163, 13, 165
    N = (1 << L) - 1
    H = (3 ** A + c) // 64
    b = v2(H)
    z = H >> b
    n, T0 = 17 * L // 8, L + 6 + b
    U = [(3 ** (A + j)).bit_length() - 1 - T0 for j in range(n + 1)]
    checks.check("source_data", L == 2 * 3 ** r + 1 and b == 1 and n == 346 and T0 == 170)
    actual_letters = actual_word(z, n)
    actual = odd_trace(z, actual_letters)
    formal = odd_trace(z, formal_word)
    checks.check("input_shape", len(formal_word) == n and formal[-1]["S"] == U[n] == 639)
    checks.check("input_prefix", formal_word[:16] == actual_letters[:16] and formal[16]["S"] == 51)
    first_valuation_mismatch = next(j for j in range(1, n + 1) if formal_word[j - 1] != actual_letters[j - 1])
    checks.check("first_failure", first_valuation_mismatch == 17)

    # Full replay from the original target includes even states between odd checkpoints.
    whole_x, whole_odd_count, first_shortcut_descent = N, 0, None
    whole_checkpoints = []
    for t in range(1, T0 + actual[-1]["S"] + 1):
        bit = whole_x % 2
        whole_odd_count += bit
        whole_x = (3 * whole_x + 1) // 2 if bit else whole_x // 2
        if whole_x < N and first_shortcut_descent is None:
            first_shortcut_descent = t
        if t == L + 6:
            checks.check("canonical_prefix", whole_x == H and whole_odd_count == A)
        if t == T0:
            checks.check("canonical_prefix", whole_x == z and whole_odd_count == A)
        if t in (169, 170, 600, 601, 602, 603, 604, 605):
            whole_checkpoints.append({"time": t, "odd_steps": whole_odd_count,
                                      "value": str(whole_x), "value_over_N": enclosure(Fraction(whole_x, N))})
    first_odd_descent = next(j for j in range(1, n + 1) if actual[j]["X"] < N)
    checks.check("actual_descent", first_shortcut_descent == 604 and first_odd_descent == 216)
    checks.check("actual_descent", actual[216]["S"] == 435 and U[216] == 433)
    checks.check("actual_replay", whole_x == actual[-1]["X"] and whole_odd_count == A + n)
    while whole_x != 1 and t < 100000:
        bit = whole_x % 2
        whole_x = (3 * whole_x + 1) // 2 if bit else whole_x // 2
        t += 1
    checks.check("actual_completion", whole_x == 1 and t == 1306)
    first_one_time = t

    # Binary path and dyadic denominator determine where parity first failed.
    formal_binary, h = binary_trace(z, binary_word(formal_word))
    actual_binary, _ = binary_trace(z, binary_word(actual_letters))
    checks.check("first_failure", h == 52 and formal_binary[:h + 1] == actual_binary[:h + 1])
    checks.check("first_failure", formal[17]["X"] == 2 * actual[17]["X"])
    checks.check("first_failure", formal[17]["X"].denominator == 1 and formal[17]["X"].numerator % 2 == 0)
    checks.check("first_failure", formal_binary[h + 1].denominator == 2)
    for t in range(h + 1, len(formal_binary)):
        checks.check("denominator_debt", v2q(formal_binary[t]) == h - t)
    for row in formal[18:]:
        j, S, B = (row[k] for k in ("j", "S", "B"))
        Q = Fraction(B, 3 ** j)
        t = Fraction(1 << S, 3 ** j)
        checks.check("frozen_chronological_precision", v2q(Q + z) == h)
        for center in (Fraction(0), Fraction(1), Fraction(-1), Fraction(5, 7), Fraction(8, 3)):
            checks.check("frozen_integral_completions", v2q(Q + center * t + z) == h)

    rho0 = Fraction(1 << T0, 3 ** A)
    zeta0 = 1 + Fraction(c * (1 << L), 3 ** A)
    for label, trace in (("actual", actual), ("formal", formal)):
        for row in trace:
            j, S, B, X = (row[k] for k in ("j", "S", "B", "X"))
            Gamma = Fraction(3 ** (A + j), 1 << (T0 + S))
            rho = 1 / Gamma
            Q = Fraction(B, 3 ** j)
            t = Fraction(1 << S, 3 ** j)
            zeta = zeta0 + rho0 * Q
            score = rho - zeta / N
            checks.check("coordinate_identity", t * X == z + Q)
            checks.check("coordinate_identity", rho == rho0 * t and rho * X == N + zeta)
            checks.check("coordinate_identity", score - 1 == rho * (1 - X / N))
            if label == "formal":
                checks.check("formal_real_survival", S <= U[j] and Gamma > 1 and score < 1 and X > N)
            else:
                checks.check("actual_exact_precision", v2q(Q + z) == S)
                checks.check("actual_source_filter", z % (1 << (S + 1)) == source_representative(row))
    for row in formal[17:]:
        checks.check("source_defect", v2(z - source_representative(row)) == h)

    # Independently lift the ordinary parameter class one bit at a time.
    s = formal[-1]["S"]
    residue = source_representative(formal[-1])
    precision = b + s + 1
    parameter_rep = inverse_checkpoint_by_bits((1 << b) * residue, precision, 0)
    checks.check("parameter_cylinder", parameter_rep == int(witness["full_parameter_representative_hex"], 16))
    checks.check("parameter_cylinder", v2(parameter_rep - 2) == b + h == 53)
    checks.check("parameter_cylinder", checkpoint_mod(2, precision, 0) == H % (1 << precision))
    checks.check("parameter_cylinder", checkpoint_mod(parameter_rep, precision, 0) == ((1 << b) * residue) % (1 << precision))

    # Carry chosen by the exact ternary suffix and the unmatched middle.
    suffix = witness["suffix_valuations"]
    suffix_trace = odd_trace(0, suffix)
    k, v, C = len(suffix), sum(suffix), suffix_trace[-1]["B"]
    linear = Fraction(3 ** n * z, 1 << s)
    Ystar = 2 * ((linear // 1 + 1) // 2) + 1
    J = ((C * pow(1 << v, -1, 3 ** k) - Ystar) * pow(2, -1, 3 ** k)) % (3 ** k)
    Y = Ystar + 2 * J
    Z = ((1 << v) * Y - C) // (3 ** k)
    checks.check("suffix_carry", J == 71 and Y == int(witness["endpoint_Y"]))
    checks.check("suffix_carry", Z == int(witness["backward_prefix_endpoint_Z"]))
    suffix_actual = actual_word(Z, k)
    checks.check("suffix_carry", suffix_actual == suffix and odd_trace(Z, suffix)[-1]["X"] == Y)
    checks.check("suffix_carry", all(row["X"] >= N for row in odd_trace(Z, suffix)))
    p, end = 16, n - k
    m, u = end - p, formal[end]["S"] - formal[p]["S"]
    x = int(actual[p]["X"])
    Dreq = (1 << u) * Z - 3 ** m * x
    Bmiddle = odd_trace(0, formal_word[p:end])[-1]["B"]
    endpoint_gap = formal[-1]["X"] - Y
    middle_gap = formal[end]["X"] - Z
    checks.check("bridge_gap", m == 321 and u == 569 and Dreq > 0)
    checks.check("bridge_gap", middle_gap == Fraction(Bmiddle - Dreq, 1 << u))
    checks.check("bridge_gap", middle_gap == Fraction(1 << v, 3 ** k) * endpoint_gap)
    checks.check("bridge_gap", endpoint_gap == Fraction(int(witness["gap_numerator_over_2_to_s"]), 1 << s))
    checks.check("bridge_gap", v2(Bmiddle - Dreq) == 1 and v2(int((1 << s) * endpoint_gap)) == h)
    full_required_prefix = (1 << formal[end]["S"]) * Z - 3 ** end * z
    checks.check("bridge_extrema", full_required_prefix == int(witness["required_prefix_offset_numerator"]))
    checks.check("bridge_extrema", full_required_prefix == 3 ** m * actual[p]["B"] + (1 << actual[p]["S"]) * Dreq)
    low_sums = [row["S"] for row in actual[:p + 1]]
    low_sums += [actual[p]["S"] + i - p for i in range(p + 1, end)]
    low_sums += [formal[end]["S"]]
    high_sums = [row["S"] for row in actual[:p + 1]]
    high_sums += [min(U[i], formal[end]["S"] - end + i) for i in range(p + 1, end + 1)]
    low_word = [y - x for x, y in zip(low_sums, low_sums[1:])]
    high_word = [y - x for x, y in zip(high_sums, high_sums[1:])]
    minimum_prefix_B = odd_trace(0, low_word)[-1]["B"]
    maximum_prefix_B = odd_trace(0, high_word)[-1]["B"]
    checks.check("bridge_extrema", minimum_prefix_B == int(witness["prefix_minimum_offset_numerator"]))
    checks.check("bridge_extrema", maximum_prefix_B == int(witness["prefix_maximum_offset_numerator"]))
    checks.check("bridge_extrema", minimum_prefix_B <= full_required_prefix <= maximum_prefix_B)
    # In an attainable numerator, peeling B_m=3^(m-1)+2^a B_(m-1)
    # forces a=v2(B_m-3^(m-1)). Follow the required endpoint, not the interpolant.
    remaining, peeled_total, decoded = Dreq, 0, []
    for i in range(1, m):
        difference = remaining - 3 ** (m - i)
        checks.check("middle_decode", difference > 0)
        a = v2(difference)
        remaining = difference >> a
        peeled_total += a
        j = p + i
        decoded.append(a)
        checks.check("middle_decode", a == actual_letters[j - 1])
        if formal[p]["S"] + peeled_total > U[j]:
            middle_first_barrier = j
            break
    else:
        raise AssertionError("expected middle barrier failure")
    checks.check("middle_decode", middle_first_barrier == 216 and len(decoded) == 200)

    # General denominator lemma controls include both kinds of wrong parity.
    exhaustive_words, wrong_even, wrong_odd = 0, 0, 0
    for start in range(1, 33):
        for length in range(1, 7):
            for bits in product((0, 1), repeat=length):
                trace, first_wrong = binary_trace(start, list(bits))
                exhaustive_words += 1
                if first_wrong is None:
                    checks.check("small_binary_control", all(X.denominator == 1 for X in trace))
                else:
                    if trace[first_wrong].numerator % 2:
                        wrong_odd += 1
                    else:
                        wrong_even += 1
                    for t in range(first_wrong + 1, len(trace)):
                        checks.check("small_binary_control", v2q(trace[t]) == first_wrong - t)

    selected = [0, 1, 16, 17, 18, 19, 20, 52, 100, 173, 214, 215, 216, 217, 337, 346]
    receipt = {
        "status": "passed",
        "scope": "Exact finite comparison: the actual source descends and reaches 1; the formal word fails its source filter. No uniform residual-family or infinite-orbit claim.",
        "provenance_baseline_commit": PROVENANCE_BASELINE,
        "execution_repo_commit": head, "input_witness": WITNESS_NAME,
        "input_receipt_sha256": sha256(witness_bytes).hexdigest(),
        "driver_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "source": {"r": r, "L": L, "N": str(N), "A": A, "H": str(H), "b": b,
                   "normalized_source_z": str(z), "canonical_shortcut_time_T0": T0,
                   "fixed_odd_checkpoint_objective_n": n},
        "actual": {"first_shortcut_descent_original_time": first_shortcut_descent,
                   "first_one_original_shortcut_time": first_one_time,
                   "first_shortcut_descent_residual_time": first_shortcut_descent - T0,
                   "first_odd_checkpoint_descent": first_odd_descent,
                   "first_odd_checkpoint_descent_residual_time": actual[216]["S"],
                   "valuation_word": actual_letters,
                   "selected_checkpoints": [coordinate_row(actual[j], z, N, A, T0, U) for j in selected],
                   "original_shortcut_checkpoints": whole_checkpoints},
        "formal": {"status": "positive dyadic pseudo-orbit after first parity error",
                   "valuation_word_rle": witness["formal_word_rle"],
                   "first_valuation_mismatch": first_valuation_mismatch,
                   "first_wrong_binary_branch_input_time": h,
                   "first_nonintegral_binary_output_time": h + 1,
                   "source_bits_matched_exactly": h,
                   "parameter_bits_matched_exactly": b + h,
                   "full_source_precision_required": s + 1,
                   "full_parameter_precision_required": precision,
                   "parameter_representative_hex": hex(parameter_rep),
                   "endpoint_reduced_denominator_exponent": s - h,
                   "selected_checkpoints": [coordinate_row(formal[j], z, N, A, T0, U) for j in selected]},
        "full_checkpoint_comparison": [
            {"j": j, "a_actual": actual[j]["a"], "a_formal": formal[j]["a"],
             "S_actual": actual[j]["S"], "S_formal": formal[j]["S"], "barrier_U": U[j],
             "formal_denominator_exponent": v2(formal[j]["X"].denominator),
             "formal_source_filter": z % (1 << (formal[j]["S"] + 1)) == source_representative(formal[j])}
            for j in range(n + 1)],
        "suffix_and_middle": {
            "suffix": suffix, "suffix_length": k, "suffix_total": v, "chosen_carry_J": J,
            "carry_interval": [0, 78], "endpoint_Y": str(Y), "suffix_start_Z": str(Z),
            "endpoint_gap": exact(endpoint_gap), "endpoint_gap_enclosure": enclosure(endpoint_gap),
            "prefix_length": p, "middle_length": m, "middle_total": u,
            "required_middle_numerator": str(Dreq), "formal_middle_numerator": str(Bmiddle),
            "required_full_prefix_numerator": str(full_required_prefix),
            "independent_full_prefix_extrema": [str(minimum_prefix_B), str(maximum_prefix_B)],
            "middle_gap": exact(middle_gap), "middle_gap_enclosure": enclosure(middle_gap),
            "middle_numerator_defect_v2": v2(Bmiddle - Dreq),
            "required_middle_first_valuation": decoded[0], "formal_middle_first_valuation": formal_word[p],
            "decoded_middle_until_barrier": decoded, "first_barrier_failure_global_index": middle_first_barrier,
            "actual_suffix_states": [str(row["X"].numerator) for row in odd_trace(Z, suffix)],
        },
        "exhaustive_denominator_controls": {"source_word_pairs": exhaustive_words,
                                            "distinct_binary_words": 126, "source_count": 32,
                                            "wrong_branch_at_even_state": wrong_even,
                                            "wrong_branch_at_odd_state": wrong_odd},
        "counts": dict(sorted(checks.counts.items())), "total_checks": sum(checks.counts.values()),
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "checks": receipt["total_checks"],
                      "first_actual_descent": first_shortcut_descent,
                      "first_formal_wrong_bit": h, "middle_first_barrier": middle_first_barrier,
                      "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
