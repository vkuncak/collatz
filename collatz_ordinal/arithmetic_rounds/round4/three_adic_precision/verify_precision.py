#!/usr/bin/env python3
"""Exact modular controls for the Round 4 Taylor and incompatibility proofs."""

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


def log_four(precision: int) -> int:
    """Compute log_3(4) modulo 3^precision using its convergent series."""
    assert precision >= 2
    modulus = 3**precision
    total = 0
    # For n>2*precision, n-v3(n)>precision, so all omitted terms vanish.
    for n in range(1, 2 * precision + 1):
        power = v3(n)
        exponent = n - power
        if exponent >= precision:
            continue
        unit = n // 3**power
        term = 3**exponent * pow(unit, -1, modulus)
        total += term if n % 2 else -term
    total %= modulus
    assert v3(total) == 1
    return total


def minimum_surplus(r: int) -> int:
    h = 1
    while 3**h <= 2 ** (h - 1) * 3 ** (r + 1):
        h += 1
    return h


def load_centers():
    path = Path(__file__).resolve().parents[2] / "round3/three_adic/verify_centers.py"
    spec = importlib.util.spec_from_file_location("round3_finite_centers", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module, path


def run_checks() -> dict:
    centers, dependency_path = load_centers()
    parameters = [(r, K) for r in range(1, 17) for K in range(1, r + 1)]
    parameters += [(r, K) for r in (32, 64) for K in (1, 2, 3, r // 2, r)]
    for r, K in parameters:
        M, precision = 3**r, K + 3 * r + 2
        modulus = 3**precision
        base = centers.center(K, precision)
        moved = centers.center(K, precision, r)
        A = 4 * 3**K * pow(2**K, -1, modulus) % modulus
        inverse = pow(1 - A, -1, modulus)
        lam = log_four(precision)
        linear = A * inverse * M % modulus
        quadratic = lam * A * pow(2, -1, modulus) * inverse**2 * M**2 % modulus
        linear_error = (moved - base - linear) % modulus
        quadratic_error = (linear_error - quadratic) % modulus
        assert v3(linear_error) == K + 2 * r + 1
        assert v3(quadratic_error) == K + 3 * r + 1
        assert quadratic_error // 3 ** (K + 3 * r + 1) % 3 == (-1) ** (K + 1) % 3
        h0 = minimum_surplus(r)
        assert h0 <= 3 * r + 1
        if r >= 2:
            assert h0 >= 2 * r + 3
        required_modulus = 3 ** (K + h0 - 1)
        assert moved % required_modulus == (base + linear + quadratic) % required_modulus

    weak_passes = {"K1": [], "K3": [], "both": []}
    for r in range(1, 65):
        M, precision = 3**r, r + 4
        modulus = 3**precision
        half = pow(2, -1, modulus)
        base1, base3 = (centers.center(K, precision) for K in (1, 3))
        assert (base3 - 2 * base1 - half) % modulus == 0
        moved1, moved3 = (centers.center(K, precision, r) for K in (1, 3))
        E = (moved3 - 2 * moved1 - half) % modulus
        assert v3(E) == r + 1
        assert E // M % 9 == 6
        if r >= 3:
            y1, y3 = moved1 % M, moved3 % M
            assert 0 < y1 < M and 0 < y3 < M
            pass1 = moved1 % (9 * M) == y1
            pass3 = moved3 % (9 * M) == y3
            assert not (pass1 and pass3)
            if pass1:
                weak_passes["K1"].append(r)
            if pass3:
                weak_passes["K3"].append(r)

    return {"status": "passed",
            "quadratic_remainder_cases": len(parameters),
            "quadratic_case_parameters": [{"r": r, "K": K} for r, K in parameters],
            "exact_linear_and_quadratic_valuations_checked": True,
            "necessary_depth_congruences_checked": len(parameters),
            "center_identity_and_signed_cross_residue_cases": 64,
            "weak_incompatibility_control_r_range": [3, 64],
            "weak_bounded_filter_passes": weak_passes,
            "uniform_quadratic_precision_proved_in_note": True,
            "uniform_K1_K3_incompatibility_proved_in_note": True,
            "uniform_all_K_absence_claimed": False,
            "new_lean_proof_claimed": False,
            "center_dependency_sha256": hashlib.sha256(dependency_path.read_bytes()).hexdigest()}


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
