#!/usr/bin/env python3
"""Finite certificate completing the algebraic-root Yu boundary theorem.

Only exact integers are used. The checker imports no repository modules.
The universal Yu theorem and the analytic height argument are external
proof dependencies; finite modular calculations do not prove them.
"""

from hashlib import sha256
from pathlib import Path
import json


def v3(n):
    assert n
    n = abs(n)
    valuation = 0
    while n % 3 == 0:
        n //= 3
        valuation += 1
    return valuation


def necessary_surplus(r):
    h = 1
    while 3**h <= 2**(h-1)*3**(r+1):
        h += 1
    return h


def main():
    coefficient_majorant = 22000*114**6*192
    cutoff, safe_constant = 64, 10**25
    assert coefficient_majorant < safe_constant
    cutoff_left = 2*3**(cutoff-1)
    cutoff_right = safe_constant*(cutoff+1)**2
    assert cutoff_left > cutoff_right
    # 3(r+1)^2-(r+2)^2=2r^2+2r-1>0 for every integer r>=1.
    assert 3*(cutoff+1)**2 > (cutoff+2)**2

    rows = []
    for r in range(1, cutoff):
        x = 3**(r-1)
        h = necessary_surplus(r)
        precision = r+h
        modulus = 3**precision
        u = pow(4, x, modulus)
        # Clear the ternary-unit denominator 2^r in E=A*u^4-u+1.
        numerator = (
            12*x*pow(u, 4, modulus)-pow(2, r, modulus)*u
            +pow(2, r, modulus)
        ) % modulus
        assert numerator != 0
        valuation = v3(numerator)
        assert valuation < precision
        # An independent arrangement using the original intermediate Z.
        z = (pow(2, 2*3**r+2-r, modulus)*pow(3, r, modulus)-1) % modulus
        alternate = (pow(2, 2*x, modulus)*z+1) % modulus
        assert numerator == pow(2, r, modulus)*alternate % modulus
        rows.append({
            "r": r,
            "h0": h,
            "required_valuation": precision,
            "observed_valuation": valuation,
            "nonzero_residue_modulo_3_to_required_valuation": str(numerator),
        })
    receipt = {
        "conclusion": "All boundary deficits K=r are excluded, using the proved Yu specialization and the finite checks below.",
        "external_dependency": "Yu1994 introductory bound on printed pp.241-242, with verified hypotheses in RESULTS.md.",
        "coefficient_integer_majorant": coefficient_majorant,
        "safe_constant": safe_constant,
        "large_r_cutoff": cutoff,
        "cutoff_left": str(cutoff_left),
        "cutoff_right": str(cutoff_right),
        "monotonicity_polynomial": "3(r+1)^2-(r+2)^2=2r^2+2r-1>0 for r>=1",
        "small_r_range": [1, cutoff-1],
        "small_r_exclusions": len(rows),
        "rows": rows,
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    destination = Path(__file__).with_name("receipt.json")
    destination.write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k != "rows"}, indent=2))


if __name__ == "__main__":
    main()
