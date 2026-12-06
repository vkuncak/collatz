#!/usr/bin/env python3
"""Exact certificates for retained-target center and merger progress.

Large exponent guards are checked with modular exponentiation only.
No source-module imports, floating-point arithmetic, or huge orbits.
"""

from __future__ import annotations

from fractions import Fraction
from functools import cache
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
CATALOG = REPO / "collatz_ordinal/counterexample_search/pattern_search/coalescence/coalescence_filters.json"


def valuation(n: int, p: int) -> int:
    assert n != 0
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


@cache
def threshold(b: int) -> int:
    assert b >= 1
    a, power_three, power_two = 1, 3, 1 << (1 + b)
    while power_three <= power_two:
        a += 1
        power_three *= 3
        power_two *= 2
    assert a >= 2
    assert 3 ** (a - 1) <= 1 << (a - 1 + b)
    return a


def log_two_mod_three(rhs: int, exponent: int) -> tuple[int, int]:
    assert exponent >= 1 and rhs % 3
    residue = 0 if rhs % 3 == 1 else 1
    modulus, period = 3, 2
    for _ in range(1, exponent):
        modulus *= 3
        lifts = [residue + k * period for k in range(3)
                 if pow(2, residue + k * period, modulus) == rhs % modulus]
        assert len(lifts) == 1
        residue = lifts[0]
        period *= 3
    assert pow(2, residue, modulus) == rhs % modulus
    assert pow(2, period, modulus) == 1
    assert pow(2, period // 2, modulus) != 1
    if exponent >= 2:
        assert pow(2, period // 3, modulus) != 1
    return residue, period


def phase_source(target: int, a: int, b: int) -> int:
    numerator = (target << b) + 1
    assert numerator % 3**a == 0
    return (numerator // 3**a << a) - 1


def replay(start: int, word: str) -> tuple[int, int | None]:
    assert start > 1
    n = start
    first_descent = None
    for k, bit in enumerate(word, 1):
        assert n > 1, ("continued after reaching one", start, k)
        assert n & 1 == int(bit), (start, k, n, bit)
        n = (3 * n + 1) // 2 if bit == "1" else n // 2
        if first_descent is None and n < start:
            first_descent = k
    return n, first_descent


def affine(word: str) -> tuple[int, int, int]:
    a, b, d = 1, 0, 1
    for bit in word:
        if bit == "1":
            a, b = 3 * a, 3 * b + d
        d *= 2
    return a, b, d


def fraction_record(x: Fraction) -> dict:
    return {"numerator": x.numerator, "denominator": x.denominator}


def symbolic_merger(a: int, b: int, forward_word: str) -> dict:
    pa, pb, pd = affine(forward_word)
    qa, qb, qd = affine("1" * a + "0" * b)
    coefficient = Fraction(qd * pa, qa * pd)
    constant = (Fraction(qd * pb, pd) - qb) / qa
    assert coefficient < 1 and constant < 0
    assert Fraction(qa, qd) * coefficient == Fraction(pa, pd)
    assert (qa * constant + qb) / qd == Fraction(pb, pd)
    return {
        "source_odd_run": a,
        "source_even_run": b,
        "forward_word": forward_word,
        "smaller_source_coefficient": fraction_record(coefficient),
        "smaller_source_constant": fraction_record(constant),
    }


def contained_in_old_class(rule: dict, old: dict) -> bool:
    return any(
        rule["exponent_modulus"] % x["exponent_modulus"] == 0
        and rule["exponent_residue"] % x["exponent_modulus"] == x["exponent_residue"]
        for x in old["coalescence_witnesses"]
    )


def mersenne_rule(b: int, old: dict) -> dict:
    a = threshold(b)
    log, period = log_two_mod_three((1 << b) - 1, a)
    residue = (log - b) % period
    assert residue % 2 == 1 and residue != 1
    assert pow(2, residue + b, 3**a) == ((1 << b) - 1) % 3**a
    rule = {
        "even_run_b": b,
        "minimal_odd_run_a": a,
        "exponent_residue": residue,
        "exponent_modulus": period,
    }
    covered = contained_in_old_class(rule, old)
    rule["covered_by_old_catalog"] = covered
    if period % 1458 == 0:
        old_residue = residue % 1458
        rule["old_residue_mod_1458"] = old_residue
        assert (old_residue in old["survivors_in_minimal_period"]) == (not covered)
    rule.update(symbolic_merger(a, b, ""))
    return rule


def main() -> None:
    old_data = json.loads(CATALOG.read_text())
    old = old_data["families"]
    assert len(old["1"]["survivors_in_minimal_period"]) == 438
    counts = {}

    phase_count = 0
    for a in range(1, 15):
        for h in range(1, 128, 2):
            source = (h << a) - 1
            if source == 1:
                continue
            after_odds = 3**a * h - 1
            b = valuation(after_odds, 2)
            target = after_odds >> b
            endpoint, _ = replay(source, "1" * a + "0" * b)
            assert endpoint == target
            assert (source < target) == (3**a > 1 << (a + b))
            assert phase_source(target, a, b) == source
            phase_count += 1
    counts["literal_complete_phase_replays"] = phase_count

    survey = [mersenne_rule(b, old["1"]) for b in range(1, 42, 2)]
    assert all(x["covered_by_old_catalog"] for x in survey[:4])
    assert survey[4]["exponent_residue"] == 20795329
    assert survey[4]["exponent_modulus"] == 28697814
    assert survey[5]["exponent_residue"] == 365512503
    assert survey[5]["exponent_modulus"] == 774840978
    for first, second in zip(survey, survey[1:]):
        assert second["minimal_odd_run_a"] >= first["minimal_odd_run_a"] + 3
    new_survey = [x for x in survey if not x["covered_by_old_catalog"]]
    normalized = []
    for rule in new_survey:
        if not any(rule["exponent_residue"] % p["exponent_modulus"] == p["exponent_residue"]
                   for p in normalized):
            normalized.append(rule)
    finite_density = sum((Fraction(1, r["exponent_modulus"]) for r in normalized), Fraction())
    old_density = Fraction(438, 1458)
    finite_fraction = finite_density / old_density
    universal_finite_fraction_bound = Fraction(27, 26) / (2 * 3**15) / old_density
    assert universal_finite_fraction_bound == Fraction(1, 8301852)
    assert finite_fraction < universal_finite_fraction_bound
    counts["symbolic_mersenne_guards_b_odd_1_through_41"] = len(survey)
    counts["new_nonoverlapping_guards_in_that_survey"] = len(normalized)

    base_lifts = []
    for residue in old["1"]["survivors_in_minimal_period"]:
        target_residue = (pow(2, residue, 2187) - 1) % 2187
        rhs = -pow(target_residue, -1, 2187) % 2187
        b, period = log_two_mod_three(rhs, 7)
        assert period == 1458 and b % 2 == 1 and b >= 9
        assert (pow(2, b, 2187) * target_residue + 1) % 2187 == 0
        assert threshold(b) >= 16
        base_lifts.append({"old_residue": residue, "canonical_even_run_b": b})
    assert len({r["canonical_even_run_b"] for r in base_lifts}) == 438
    counts["old_mersenne_residues_with_a_constructive_finer_lift"] = len(base_lifts)

    small_mersenne_mergers = 0
    for exponent in range(3, 160, 2):
        target = (1 << exponent) - 1
        for b in range(1, exponent, 2):
            a = threshold(b)
            if a >= exponent:
                continue
            if ((target << b) + 1) % 3**a == 0:
                source = phase_source(target, a, b)
                assert 1 < source < target
                assert replay(source, "1" * a + "0" * b)[0] == target
                small_mersenne_mergers += 1
    counts["literal_small_mersenne_mergers_L_odd_3_through_159"] = small_mersenne_mergers

    defect_rules = []
    for defect, expected_residue, expected_k in [(5, 150859871, 2389), (17, 152993511, 8533)]:
        b, a = 10, 19
        d = (3 * defect - 1) // 2
        k = (d * 2**b - 1) // 3
        log, period = log_two_mod_three(k, a - 1)
        residue = (log - b + 1) % period
        assert (k, residue, period) == (expected_k, expected_residue, 258280326)
        assert pow(2, residue + b - 1, 3 ** (a - 1)) == k
        record = {"defect": defect, "K": k, "exponent_residue": residue,
                  "exponent_modulus": period, "old_residue_mod_1458": residue % 1458}
        assert record["old_residue_mod_1458"] in old[str(defect)]["survivors_in_minimal_period"]
        assert not contained_in_old_class(record, old[str(defect)])
        record.update(symbolic_merger(a, b, "1"))
        assert record["smaller_source_coefficient"] == fraction_record(Fraction(268435456, 387420489))
        assert record["smaller_source_constant"] == fraction_record(Fraction(-297767241, 387420489))
        defect_rules.append(record)
    counts["new_symbolic_defect_guards"] = len(defect_rules)

    # A small independent actual merger for the same source word, without
    # materializing either enormous fixed-defect exponent.
    a, b = 19, 10
    h = ((1 + (1 << b)) * pow(3**a, -1, 1 << (b + 1))) % (1 << (b + 1))
    source = (h << a) - 1
    target = (3**a * h - 1) >> b
    original = (2 * target - 1) // 3
    assert (2 * target - 1) % 3 == 0
    assert source < original
    assert replay(source, "1" * a + "0" * b)[0] == replay(original, "1")[0] == target

    a, b = 13, 7
    log, period = log_two_mod_three((1 << b) - 1, a)
    residue = (log - b) % period
    assert (residue, period) == (953159, 1062882)
    j_residue, j_period = (residue + 1) // 6, period // 6
    assert (j_residue, j_period) == (158860, 177147)
    reset_rule = {"parameter_residue": j_residue, "parameter_modulus": j_period,
                  "mersenne_exponent_residue": residue, "mersenne_exponent_modulus": period}
    reset_rule.update(symbolic_merger(a, b, "110"))
    assert reset_rule["smaller_source_coefficient"] == fraction_record(Fraction(131072, 177147))
    assert reset_rule["smaller_source_constant"] == fraction_record(Fraction(-103419, 177147))
    intersections = []
    for old_residue, old_modulus, expected_r, expected_m in [(6, 32, 2638918, 5668704),
                                                           (38, 512, 76332070, 90699264)]:
        lift = ((old_residue - j_residue) * pow(j_period, -1, old_modulus)) % old_modulus
        merged_r, merged_m = j_residue + lift * j_period, j_period * old_modulus
        assert (merged_r, merged_m) == (expected_r, expected_m)
        assert merged_r % old_modulus == old_residue
        assert merged_r % j_period == j_residue
        intersections.append({"old_residue": old_residue, "old_modulus": old_modulus,
                              "intersection_residue": merged_r, "intersection_modulus": merged_m})
    reset_rule["old_residual_intersections"] = intersections

    # Independent small replay of both words in the reset merger identity.
    original = (103419 * pow(131072, -1, 177147)) % 177147
    original += ((3 - original) * pow(177147, -1, 8) % 8) * 177147
    original += 8 * 177147
    source = (131072 * original - 103419) // 177147
    assert 1 < source < original and original % 8 == 3
    target = replay(original, "110")[0]
    assert replay(source, "1" * 13 + "0" * 7)[0] == target
    counts["literal_small_surrogate_replays_of_new_merger_words"] = 2

    obstruction_rows = []
    obstruction_b_cases = 0
    for r in range(1, 7):
        d = 3**r
        exponent = 2 * d + 1
        n = (1 << exponent) - 1
        assert valuation(n - 1, 3) == r + 1
        for b in range(1, 2 * d, 2):
            actual = valuation((n << b) + 1, 3)
            assert actual == 1 + valuation(b, 3)
            assert 3**actual <= 3 * b < 1 << (b + 1)
            assert 3**actual < 1 << (actual + b)
            obstruction_b_cases += 1
        assert exponent % 1458 in old["1"]["survivors_in_minimal_period"]
        h = valuation(exponent + 1, 2)
        assert h == (3 if r % 2 else 2)
        endpoint, first_descent = replay(n, "1" * exponent + "01" + "0" * h)
        assert first_descent is None and endpoint > n
        assert endpoint == (3 ** (exponent + 1) - 1) >> (h + 2)
        obstruction_rows.append({"r": r, "exponent": exponent, "old_residue": exponent % 1458,
                                 "successor_even_run": h, "allowed_odd_b_checked": d})
    counts["explicit_obstruction_parameters_r_1_through_6"] = len(obstruction_rows)
    counts["all_allowed_odd_b_in_those_obstruction_cases"] = obstruction_b_cases

    phase_count = 0
    for exponent in range(3, 256, 4):
        n = (1 << exponent) - 1
        h = valuation(exponent + 1, 2)
        assert h >= 2
        word = "1" * exponent + "01" + "0" * h
        endpoint, first_descent = replay(n, word)
        assert endpoint == (3 ** (exponent + 1) - 1) >> (h + 2)
        assert endpoint % 2 == 1
        assert (first_descent is not None) == (exponent == 3)
        assert (endpoint < n) == (exponent == 3)
        if exponent >= 7:
            aa, _, dd = affine(word)
            assert aa > dd
        phase_count += 1
    counts["successor_phase_exponents_3_mod_4_through_255"] = phase_count

    receipt = {
        "date": "2026-12-06", "status": "all exact checks passed",
        "scope": "Parameterized proofs with symbolic large guards and finite elementary replay; no universal convergence claim.",
        "materialized_new_large_exponent_inputs": False,
        "maximum_materialized_pattern_exponent": 1459,
        "counts": counts,
        "mersenne_minimal_phase_survey": survey,
        "finite_survey_new_guard_density_among_all_exponents": fraction_record(finite_density),
        "finite_survey_fraction_removed_from_old_residual": fraction_record(finite_fraction),
        "all_finite_collections_fraction_bound": fraction_record(universal_finite_fraction_bound),
        "all_old_mersenne_residues_finer_lifts": base_lifts,
        "new_defect_rules": defect_rules,
        "new_reset_rule": reset_rule,
        "explicit_uncovered_family_checks": obstruction_rows,
        "source_sha256": {
            "NOTE.md": hashlib.sha256((HERE / "NOTE.md").read_bytes()).hexdigest(),
            "check_progress.py": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            str(CATALOG.relative_to(REPO)): hashlib.sha256(CATALOG.read_bytes()).hexdigest(),
        },
    }
    (HERE / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "counts": counts}, sort_keys=True))


if __name__ == "__main__":
    main()
