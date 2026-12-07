#!/usr/bin/env python3
"""Regenerate the finite Padé certificate; verification needs no SymPy."""

from __future__ import annotations

import hashlib
import json
from functools import reduce
from math import gcd
from pathlib import Path

import sympy
from sympy.series.approximants import approximants


HERE = Path(__file__).resolve().parent


def main() -> None:
    z = sympy.Symbol("z")
    coefficients = [sympy.Integer(1 - 2 * (n.bit_count() & 1)) for n in range(190)]
    wanted = set(range(40, 81))
    catalogue = {}
    for rational in approximants(coefficients[:], z):
        numerator, denominator = rational.as_numer_denom()
        numerator = sympy.Poly(numerator, z)
        denominator = sympy.Poly(denominator, z)
        degree = max(numerator.degree(), denominator.degree())
        if degree > 80:
            break
        if degree < 39:
            continue
        pp = [int(numerator.nth(j)) for j in range(degree + 1)]
        qq = [int(denominator.nth(j)) for j in range(degree + 1)]
        common = reduce(gcd, pp + qq)
        if qq[0] < 0:
            common = -common
        pp = [value // common for value in pp]
        qq = [value // common for value in qq]
        first = None
        for order in range(180):
            value = sum(qq[j] * int(coefficients[order - j])
                        for j in range(min(order, degree) + 1))
            if order <= degree:
                value -= pp[order]
            if value:
                first = (order, value)
                break
        if first is None or first[0] % 2:
            continue
        d = first[0] // 2
        if d not in wanted or degree > d or not qq[0] & 1:
            continue
        if first[1] % 4 != 2:
            continue
        while len(pp) > 1 and pp[-1] == 0:
            pp.pop()
        while len(qq) > 1 and qq[-1] == 0:
            qq.pop()
        catalogue[d] = {
            "d": d, "error_order": first[0], "leading_error": first[1],
            "numerator_coefficients_low_first": pp,
            "denominator_coefficients_low_first": qq,
        }
        if wanted == set(catalogue):
            break
    assert set(catalogue) == wanted
    result = {
        "schema": 1,
        "purpose": "Finite exact polynomial certificate, independently checked by verify_pade.py",
        "generation": {"library": "SymPy", "version": sympy.__version__,
                       "function": "sympy.series.approximants.approximants",
                       "formal_input_coefficients": len(coefficients)},
        "coefficient_order": "ascending powers of z",
        "entries": [catalogue[d] for d in sorted(catalogue)],
        "generator_source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    path = HERE / "pade_catalogue.json"
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"entries": len(catalogue), "path": str(path),
                      "maximum_l1_norm": max(sum(map(abs, row[key]))
                          for row in catalogue.values()
                          for key in ("numerator_coefficients_low_first",
                                      "denominator_coefficients_low_first"))}))


if __name__ == "__main__":
    main()
