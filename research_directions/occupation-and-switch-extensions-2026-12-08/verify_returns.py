#!/usr/bin/env python3
"""Exact finite premises and controls for the return/sign-change theorem.

Uniform statements rely on the accompanying proofs.  No floating-point
logarithms, enormous residual-source materialization, or Lean replay is used.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
F = Fraction
CHECKS: Counter[str] = Counter()


def check(condition: bool, label: str) -> None:
    if not condition:
        raise AssertionError(label)
    CHECKS[label] += 1


def text_fraction(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def numerator(word: tuple[int, ...]) -> int:
    cumulative = 0
    result = 0
    for i, a in enumerate(word):
        result += 3 ** (len(word) - 1 - i) * 2**cumulative
        cumulative += a
    return result


def compositions(total: int, parts: int):
    if parts == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - parts + 2):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def separation() -> list[dict]:
    rows = []
    for d in range(1, 53):
        k = (3**d).bit_length() - 1
        value = 3 ** (61 * d)
        lower = 1 << (61 * k + 1)
        upper = 1 << (61 * (k + 1) - 1)
        check(lower < value < upper, "exact_separation_pair")
        check(k + 4 <= 86, "return_total_at_most_86")
        check(k + 4 - d <= 34, "excess_total_at_most_34")
        rows.append({
            "odd_length": d,
            "floor_log2_3_power": k,
            "lower_power_of_two_exponent": 61 * k + 1,
            "middle_power_of_three_exponent": 61 * d,
            "upper_power_of_two_exponent": 61 * (k + 1) - 1,
            "strict_comparisons_pass": True,
        })
    check(2**84 < 3**53, "next_length_positive_gap")
    check(3 ** (61 * 53) < 2 ** (61 * 84 + 1),
          "length_53_fails_one_over_61_separation")
    check(3**52 < 2**83, "dictionary_numerator_height_input")
    check(244 * F(1, 61) == 4, "same_sign_run_boundary")
    return rows


def exact_constants() -> dict:
    a = F(180677, 9000000)
    b = F(66073559, 3000000)
    beta = a - F(3, 212)
    constant = b + 1
    check(beta == F(2825881, 477000000) > 0, "short_return_slope")
    check(constant == F(69073559, 3000000), "short_return_constant")
    check(beta / 245 == F(2825881, 116865000000), "both_signs_slope")
    check((constant + 244) / 245 == F(801073559, 735000000),
          "both_signs_constant")
    check(F(3, 2) * (163 + 19) - 163 - 61 == F(163 - 65, 2),
          "source_precision_lower_bound_algebra")
    check(3**2 > 2**3, "kappa_greater_than_three_halves")
    return {
        "occupation_slope": text_fraction(a),
        "occupation_constant": text_fraction(b),
        "short_return_slope": text_fraction(beta),
        "short_return_constant": text_fraction(constant),
        "both_signs_slope": text_fraction(beta / 245),
        "both_signs_constant": text_fraction((constant + 244) / 245),
        "maximum_short_returns_per_same_sign_run": 243,
    }


def gap_controls() -> dict:
    sets = 0
    for span in range(1, 13):
        for mask in range(1 << span):
            visits = [i for i in range(span) if mask & (1 << i)]
            gaps = [b - a for a, b in zip(visits, visits[1:])]
            for bound in (1, 2, 3, 5, 52):
                short = sum(g <= bound for g in gaps)
                lower = len(visits) - 1 - (span - 1) // (bound + 1)
                check(short >= lower, "exhaustive_visit_gap_count")
            sets += 1
    return {"maximum_cut_length": 12, "visit_sets": sets,
            "short_gap_bounds": [1, 2, 3, 5, 52]}


def height_controls() -> dict:
    words = 0
    for total in range(1, 11):
        for length in range(1, min(total, 6) + 1):
            for word in compositions(total, length):
                value = numerator(word)
                sharp = (3 ** (length - 1)
                         + 2 ** (total - length + 1)
                         * (3 ** (length - 1) - 2 ** (length - 1)))
                check(0 < value <= sharp < 3**length * 2 ** (total - length),
                      "ordered_numerator_height")
                words += 1
    return {"positive_words": words, "maximum_total": 10,
            "maximum_odd_length": 6}


def actual_r4_returns() -> dict:
    L, p = 163, 16
    target = 2**L - 1
    source = (3 ** (L + 2) + 13) // 128
    state, total = source, 0
    words = []
    visits = []
    first_failure = None
    for i in range(347):
        barrier = (3 ** (L + i + 2)).bit_length() - 1 - L - 7
        if total > barrier:
            first_failure = i
            break
        check(state >= target, "r4_original_target_before_failure")
        if i > p and barrier - total <= 3:
            gamma = F(3 ** (L + i + 2), 2 ** (L + 7 + total))
            check(1 < gamma < 16, "r4_shallow_coefficient_band")
            check(target <= state < 17 * target, "r4_near_target_visit")
            visits.append({"index": i, "total": total,
                           "slack": barrier - total, "state": state,
                           "Gamma": gamma})
        transformed = 3 * state + 1
        valuation = (transformed & -transformed).bit_length() - 1
        state = transformed >> valuation
        total += valuation
        words.append(valuation)
    check(first_failure == 216, "r4_known_infeasibility_boundary")
    check([v["index"] for v in visits] == [209, 210, 211, 213, 214, 215],
          "r4_shallow_visit_indices")
    rows = []
    product = F(1)
    for left, right in zip(visits, visits[1:]):
        d = right["index"] - left["index"]
        w = right["total"] - left["total"]
        word = tuple(words[left["index"]:right["index"]])
        rho = F(3**d, 2**w)
        product *= rho
        check(sum(word) == w and len(word) == d, "r4_return_word_clock")
        check(2**w * right["state"] == 3**d * left["state"] + numerator(word),
              "r4_actual_return_affine_identity")
        check(rho == right["Gamma"] / left["Gamma"],
              "r4_exact_return_coefficient_transport")
        k = (3**d).bit_length() - 1
        check(max(d, k - 3) <= w <= k + 4, "r4_return_total_bound")
        check(w <= 86 and d <= 52, "r4_short_dictionary_membership")
        if rho > 1:
            check(rho**61 > 2, "r4_positive_return_separation")
            sign = "+"
        else:
            check(rho**61 < F(1, 2), "r4_negative_return_separation")
            sign = "-"
        rows.append({"start_index": left["index"], "end_index": right["index"],
                     "odd_length": d, "total": w, "word": list(word),
                     "coefficient_ratio": text_fraction(rho), "sign": sign})
    check(product == visits[-1]["Gamma"] / visits[0]["Gamma"],
          "r4_global_return_telescope")
    signs = [row["sign"] for row in rows]
    check(signs == ["+", "+", "-", "-", "+"], "r4_return_signs")
    return {
        "r": 4, "L": L, "first_infeasible_odd_index": first_failure,
        "visits": [{"index": v["index"], "total": v["total"],
                    "slack": v["slack"], "state": str(v["state"]),
                    "Gamma": text_fraction(v["Gamma"])} for v in visits],
        "returns": rows,
        "sign_changes": sum(a != b for a, b in zip(signs, signs[1:])),
        "scope": "actual finite pre-descent control; not a full-horizon survivor",
    }


def main() -> None:
    CHECKS.clear()
    result = {
        "status": "passed",
        "scope": "Exact finite premises and controls for the written conditional "
                 "return dictionary and sign-change proofs; no source-dependent "
                 "upper bound, uniform descent theorem, or Lean replay.",
        "separation_certificate": separation(),
        "constants": exact_constants(),
        "gap_controls": gap_controls(),
        "height_controls": height_controls(),
        "actual_r4_control": actual_r4_returns(),
        "checks": dict(CHECKS),
        "total_checks": sum(CHECKS.values()),
    }
    files = [Path(__file__).resolve(), HERE / "RETURN_DICTIONARY_AND_SIGN_CHANGES.md"]
    result["source_sha256"] = {
        path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in files
    }
    output = HERE / "returns_receipt.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "passed", "checks": result["total_checks"],
                      "separation_lengths": 52, "r4_shallow_visits": 6,
                      "output": output.name}))


if __name__ == "__main__":
    main()
