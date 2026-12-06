"""Produce positive integers with exact expanding critical parity prefixes.

No floating point is used.  The resulting finite-prefix certificate is
not a claim that the trajectory continues to expand after the prefix.
"""

from __future__ import annotations

import json
from pathlib import Path

from compressed_cycles import affine_exact


TOTAL = 217_976_794_617
ODDS = 137_528_045_312


def ceil_div(n: int, d: int) -> int:
    return (n + d - 1) // d


def build(length: int) -> dict:
    bits = "".join(str(ceil_div((j + 1) * ODDS, TOTAL) - ceil_div(j * ODDS, TOTAL))
                   for j in range(length))
    # Every exact prefix multiplier is greater than one.  This verifies
    # no descent throughout the stated prefix, for every positive lift.
    a, d = 1, 1
    for bit in bits:
        d *= 2
        if bit == "1":
            a *= 3
        assert a > d
    aa, dd, b = affine_exact(bits)
    assert (a, d) == (aa, dd)
    residue = (-b * pow(a, -1, d)) % d
    assert residue & 1 and residue > 1 << 73
    representatives = []
    for lift in (0, 1):
        n = residue + lift * d
        numerator = a * n + b
        assert numerator % d == 0
        endpoint = numerator // d
        assert endpoint > n
        # Independent finite arithmetic control on the first 256 steps.
        control = n
        for bit in bits[:256]:
            assert control % 2 == int(bit)
            control = (3 * control + 1) // 2 if control & 1 else control // 2
        representatives.append({"lift": lift, "start_hex": hex(n),
                                "start_bits": n.bit_length(),
                                "prefix_endpoint_hex": hex(endpoint),
                                "prefix_endpoint_bits": endpoint.bit_length()})
    return {"prefix_length": length, "odd_count": bits.count("1"),
            "prefix_head": bits[:128], "residue_hex": hex(residue),
            "affine_offset_hex": hex(b),
            "strictly_expanding_multiplier_at_every_positive_prefix": True,
            "representatives": representatives}


def main():
    record = {"scope": "finite positive starts, with no first descent through the specified prefix",
              "mechanical_rule": "bit_j=ceil((j+1)*ODDS/TOTAL)-ceil(j*ODDS/TOTAL)",
              "TOTAL": TOTAL, "ODDS": ODDS,
              "cases": [build(n) for n in (1000, 10000, 100000)]}
    path = Path(__file__).with_name("critical_prefix_candidates.json")
    path.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({"file": str(path),
                      "cases": [{"prefix_length": c["prefix_length"], "odd_count": c["odd_count"],
                                 "start_bits": [r["start_bits"] for r in c["representatives"]]}
                                for c in record["cases"]]}, indent=2))


if __name__ == "__main__":
    main()
