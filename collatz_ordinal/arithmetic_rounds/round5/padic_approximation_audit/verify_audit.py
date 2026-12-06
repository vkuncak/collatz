#!/usr/bin/env python3
"""Independent exact checks for the boundary approximation audit.

No repository imports, floating-point calculations, or numerical p-adic
packages. These checks do not establish a uniform absence of candidates.
"""

from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
import json


def v3(n):
    if not n:
        raise ValueError("zero has no finite valuation")
    n = abs(n)
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def residue_valuation(n, precision):
    n %= 3**precision
    if not n:
        raise ValueError("precision insufficient to certify a valuation")
    return v3(n)


def log1p(z, precision):
    """log(1+z) modulo 3**precision, for z divisible by 3."""
    modulus = 3**precision
    z %= modulus
    if not z:
        return 0
    valuation = v3(z)
    unit = z // 3**valuation
    total, unit_power = 0, 1
    # n >= 2*precision has n-v3(n) >= precision; all omitted terms vanish.
    for n in range(1, 2*precision):
        unit_power = unit_power * unit % modulus
        denominator_valuation = v3(n)
        exponent = n*valuation - denominator_valuation
        if exponent < precision:
            term = (pow(3, exponent, modulus) * unit_power
                    * pow(n // 3**denominator_valuation, -1, modulus))
            total += term if n % 2 else -term
    return total % modulus


def independent_log4(precision):
    """2*atanh(3/5), independent of the alternating log(1+3) series."""
    modulus = 3**precision
    total = 0
    for n in range(1, 2*precision, 2):
        denominator_valuation = v3(n)
        exponent = n - denominator_valuation
        if exponent < precision:
            total += (2 * pow(3, exponent, modulus)
                      * pow(5, -n, modulus)
                      * pow(n // 3**denominator_valuation, -1, modulus))
    return total % modulus


def h0(r):
    h = 1
    while 3**h <= 2**(h-1) * 3**(r+1):
        h += 1
    return h


def multiply(a, b, degree):
    c = [Fraction(0)] * (degree+1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i+j <= degree:
                c[i+j] += x*y
    return c


def check_formal_series(degree=16):
    # Construct eta=1+A*eta**4 recursively, without a closed formula.
    eta = [Fraction(1)] + [Fraction(0)]*degree
    for n in range(1, degree+1):
        square = multiply(eta, eta, n-1)
        fourth = multiply(square, square, n-1)
        eta[n] = fourth[n-1]
    # (log eta)' * eta = eta' gives an independent logarithm recurrence.
    logarithm = [Fraction(0)]*(degree+1)
    for n in range(1, degree+1):
        logarithm[n] = eta[n] - sum(
            Fraction(i, n)*logarithm[i]*eta[n-i]
            for i in range(1, n)
        )
        assert logarithm[n] == Fraction(comb(4*n-1, n-1), n)
    return [str(x) for x in logarithm[1:5]]


def check_boundary(max_r=200):
    precision = 4*max_r+20
    modulus = 3**precision
    logarithm = log1p(3, precision)
    assert logarithm == independent_log4(precision)
    rows, passed, max_excess = [], [], (0, 0)
    for r in range(1, max_r+1):
        x = 3**(r-1)
        a = 12*x*pow(2, -r, modulus) % modulus
        u = pow(4, x, modulus)
        numerator = (a*pow(u, 4, modulus)-u+1) % modulus
        numerator_v = residue_valuation(numerator, precision)

        # Hensel fixed-point iteration; its contraction improves r digits.
        eta = 1
        for _ in range((precision+r-1)//r):
            eta = (1+a*pow(eta, 4, modulus)) % modulus
        assert (a*pow(eta, 4, modulus)-eta+1) % modulus == 0
        logarithm_eta = log1p(eta-1, precision)
        assert logarithm_eta % x == 0
        reduced_precision = precision-r+1
        reduced_modulus = 3**reduced_precision
        lam_r = logarithm_eta // x % reduced_modulus

        # The exact logarithmic isometry used in the proof.
        assert residue_valuation(logarithm-lam_r, reduced_precision) == (
            numerator_v-r+1
        )
        R1 = 12*pow(2, -r, reduced_modulus) % reduced_modulus
        R2 = (R1 + 168*pow(3, r, reduced_modulus)
              * pow(2, -2*r, reduced_modulus)) % reduced_modulus
        R3 = (R2 + 3520*pow(3, 2*r, reduced_modulus)
              * pow(2, -3*r, reduced_modulus)) % reduced_modulus
        tails = [residue_valuation(lam_r-R, reduced_precision)
                 for R in (R1, R2, R3)]
        if r >= 2:
            assert tails[0] == r+1
        assert tails[1:] == [2*r, 3*r+1]

        threshold = r+h0(r)
        if r % 2:
            assert numerator_v == r
        if r >= 2:
            assert h0(r) >= 2*r+3
        if r >= 4:
            assert h0(r) <= 3*r
        if numerator_v >= threshold:
            passed.append(r)
        if numerator_v-r > max_excess[1]:
            max_excess = (r, numerator_v-r)
        rows.append({
            "r": r,
            "h0": h0(r),
            "inverse_numerator_valuation": numerator_v,
            "required_valuation": threshold,
            "rational_truncation_errors": [
                residue_valuation(logarithm-R, reduced_precision)
                for R in (R1, R2, R3)
            ],
        })
    return {
        "r_range": [1, max_r],
        "logarithm_precision": precision,
        "independent_logarithm_series_agree": True,
        "formal_root_and_logarithmic_isometry_checks": max_r,
        "truncation_tail_checks": 3*max_r-1,
        "indices_passing_necessary_boundary_valuation": passed,
        "maximum_numerator_valuation_excess": list(max_excess),
        "rows": rows,
    }


def main():
    formal = check_formal_series()
    receipt = {
        "scope": "Exact finite controls; no uniform boundary exclusion.",
        "yu_integer_majorant": 22000*29**6*32,
        "yu_majorant_below_10_to_15": 22000*29**6*32 < 10**15,
        "formal_coefficients_checked": 16,
        "first_four_logarithm_coefficients": formal,
        "boundary": check_boundary(),
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    assert receipt["yu_majorant_below_10_to_15"]
    destination = Path(__file__).with_name("receipt.json")
    destination.write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k != "boundary"}, indent=2))
    print(json.dumps({k:v for k,v in receipt["boundary"].items() if k != "rows"}, indent=2))


if __name__ == "__main__":
    main()
