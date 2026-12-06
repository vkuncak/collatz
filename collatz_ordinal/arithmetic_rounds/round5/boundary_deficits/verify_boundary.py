#!/usr/bin/env python3
"""Exact controls and uniform residue certificates for boundary deficits."""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path


def v3(n: int) -> int:
    assert n != 0
    n, result = abs(n), 0
    while n % 3 == 0:
        n //= 3
        result += 1
    return result


def load_logarithm():
    path = Path(__file__).resolve().parents[2] / "round4/three_adic_precision/verify_precision.py"
    spec = importlib.util.spec_from_file_location("round4_logarithm_series", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.log_four, path


def cofactors(j: int) -> list[int]:
    assert j >= 0
    return [u for u in range(1, (9 * 3**j) // 5 + 1) if u % 3]


def exponent_two(target: int, precision: int) -> int:
    """Exact discrete logarithm to base two modulo 3^precision."""
    assert precision >= 1 and target % 3
    residue = 0 if target % 3 == 1 else 1
    period, modulus = 2, 3
    for _ in range(1, precision):
        modulus *= 3
        lifts = [residue + digit * period for digit in range(3)
                 if pow(2, residue + digit * period, modulus) == target % modulus]
        assert len(lifts) == 1
        residue = lifts[0]
        period *= 3
    assert 0 <= residue < 2 * 3 ** (precision - 1)
    assert pow(2, residue, 3**precision) == target % 3**precision
    return residue


def minimum_surplus(r: int) -> int:
    h = r + 2
    while 3**h <= 2 ** (h - 1) * 3 ** (r + 1):
        h += 1
    return h


def run_checks() -> dict:
    log_four, dependency_path = load_logarithm()
    eta_cache = {}

    def eta(precision: int) -> int:
        if precision not in eta_cache:
            eta_cache[precision] = log_four(precision + 1) // 3
            assert eta_cache[precision] % 3 == 1
            # Independent finite-power derivative of 4^x at zero:
            # (4^(3^(p-1))-1)/3^p = eta mod 3^p.
            power_residue = pow(4, 3 ** (precision - 1), 3 ** (2 * precision)) - 1
            assert power_residue % 3**precision == 0
            assert power_residue // 3**precision == eta_cache[precision]
        return eta_cache[precision]

    numerator_cases = 0
    weak_passes = []
    for r in range(1, 25):
        M = 3**r
        for j in range(min(3, r - 1) + 1):
            K, c = r - j, 2 * M + 2 - (r - j)
            modulus = 3**K
            for u in cofactors(j):
                b = 2 * u * 3 ** (K - 1)
                expanded_modulus = modulus**2
                numerator = (3**K * pow(2, b + c, expanded_modulus)
                             - pow(2, b, expanded_modulus) + 1) % expanded_modulus
                assert numerator % modulus == 0
                actual_G = numerator // modulus
                limiting_G = (pow(2, 2 - K, modulus) - u * eta(K)) % modulus
                assert actual_G == limiting_G
                if limiting_G == 0:
                    weak_passes.append({"r": r, "j": j, "K": K, "u": u})
                numerator_cases += 1

    table_comparisons = 0
    residue_tables = []
    previous = {}
    for precision in range(1, 9):
        modulus, period = 3**precision, 2 * 3 ** (precision - 1)
        table, value = {}, 1
        for exponent in range(period):
            assert value not in table
            table[value] = exponent
            value = 2 * value % modulus
        assert value == 1 and len(table) == period
        bands = []
        for j in range(4):
            branches = []
            for u in cofactors(j):
                target = u * eta(precision) % modulus
                exponent = exponent_two(target, precision)
                assert exponent == table[target]
                residue = (j + 2 - exponent) % period
                if precision > 1:
                    assert residue % (period // 3) == previous[j, u]
                previous[j, u] = residue
                branches.append({"u": u, "r_residue": residue})
                table_comparisons += 1
            bands.append({"j": j, "valid_for_r_at_least": j + precision,
                          "branches": branches,
                          "allowed_r_residues": sorted({b["r_residue"] for b in branches})})
        residue_tables.append({"precision": precision, "period": period, "bands": bands})

    # A single uniform residue class handles the entire infinite range
    # r>=64. The initial 63 values are checked individually, without
    # expanding the enormous original Mersenne inputs.
    precision = 64
    period = 2 * 3 ** (precision - 1)
    exponent = exponent_two(eta(precision), precision)
    residue = (2 - exponent) % period
    first = residue
    if first < precision:
        first += ((precision - first + period - 1) // period) * period
    exceptions = []
    for r in range(1, precision):
        modulus = 3**r
        difference = (pow(2, 2 - r, modulus) - eta(r)) % modulus
        if difference:
            exceptions.append({"r": r, "excluded_by": "limiting_congruence",
                               "first_failing_ternary_precision": v3(difference) + 1})
            continue
        # Retain a meaningful fallback if a short index passes the leading
        # congruence: test the already-proved full necessary odd depth.
        M, K = 3**r, r
        b, c = 2 * 3 ** (r - 1), 2 * M + 2 - r
        a0 = K + minimum_surplus(r)
        inverse_modulus = 3**a0
        numerator = (3**K * pow(2, b + c, inverse_modulus)
                     - pow(2, b, inverse_modulus) + 1) % inverse_modulus
        assert numerator != 0, "A small maximal-deficit branch needs additional analysis"
        exceptions.append({"r": r, "excluded_by": "necessary_odd_depth",
                           "required_depth": a0, "actual_valuation": v3(numerator)})
    assert len(exceptions) == precision - 1

    return {"status": "passed", "direct_numerator_congruence_cases": numerator_cases,
            "numerator_control_r_range": [1, 24], "numerator_control_j_range": [0, 3],
            "weak_limiting_filter_passes": weak_passes,
            "discrete_log_checks_against_full_power_tables": table_comparisons,
            "eta_series_compared_with_independent_power_limit": len(eta_cache),
            "uniform_residue_tables": residue_tables,
            "maximal_deficit_certificate": {
                "precision": precision, "uniform_range_r_at_least": precision,
                "period": period, "necessary_r_residue": residue,
                "eta_mod_3_to_precision": eta(precision),
                "verified_power_exponent": exponent,
                "first_permitted_r_in_uniform_range": first,
                "small_exception_checks": exceptions,
                "small_parameters_all_excluded": True,
                "any_possible_maximal_deficit_index_at_least": first,
                "remaining_residue_class_not_claimed_to_have_a_source": True},
            "uniform_fixed_cofactor_spacing_proved_in_note": True,
            "uniform_all_K_absence_claimed": False,
            "new_lean_proof_claimed": False,
            "logarithm_dependency_sha256": hashlib.sha256(dependency_path.read_bytes()).hexdigest()}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    receipt = run_checks()
    receipt["source_sha256"] = {
        name: hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest()
        for name in ("NOTE.md", Path(__file__).name)}
    text = json.dumps(receipt, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
