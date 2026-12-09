#!/usr/bin/env python3
"""Reproduce the scoped center-word probes using integer numerators.

This is a complete finite search for the recorded guards and budgets.
It is not a universal nonexistence result. All arithmetic is exact.
"""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MAX_LENGTH = 30


def explore(numerator, denominator, clock=None):
    """Keep a fixed denominator; deduplicate by (numerator, odd count)."""
    assert denominator % 3
    states = {(numerator, 0): ""}
    terminal_count = 0
    contractions = []
    equality = []
    odd_cap = None if clock is None else 4 * clock + 14
    for length in range(1, MAX_LENGTH + 1):
        nxt = {}
        for (num, odd), word in states.items():
            nxt.setdefault((2 * num, odd), word + "E")
            candidate = 2 * num - denominator
            if candidate % 3 == 0 and (odd_cap is None or odd < odd_cap):
                child = candidate // 3
                # A multiple of three cannot return to the unit residue 20.
                if child % 3:
                    nxt.setdefault((child, odd + 1), word + "O")
        states = nxt
        for (num, odd), word in states.items():
            if (num - 20 * denominator) % 27:
                continue
            terminal_count += 1
            c = max(1, (odd + 2) // 4) if clock is None else clock
            rho = Fraction(2**length * 3**(4*c), 2**(6*c) * 3**odd)
            item = {
                "length": length, "odd_count": odd, "clock_blocks": c,
                "word": word, "rho": str(rho),
                "terminal_center": str(Fraction(num, denominator)),
            }
            if rho < 1:
                contractions.append(item)
            elif rho == 1:
                equality.append(item)
    return {
        "center": str(Fraction(numerator, denominator)),
        "clock_blocks": clock,
        "max_inverse_length": MAX_LENGTH,
        "max_odd_count": odd_cap,
        "terminal_s_records": terminal_count,
        "retained_states_at_final_length": len(states),
        "contracting_records": contractions,
        "equality_records": equality,
    }


def actual_source_bases(c):
    modulus3, modulus2 = 3**18, 64**c
    residue2 = (-65 * pow(17, -1, modulus2)) % modulus2
    bases = []
    for unit in (1, 2):
        residue3 = 20 + 3**17 * unit
        x = residue3 + modulus3 * (
            (residue2 - residue3) * pow(modulus3, -1, modulus2) % modulus2
        )
        assert x > 20 and x < modulus3 * modulus2
        assert x % modulus3 == residue3
        assert (17*x + 65) % modulus2 == 0
        z = x
        for bit in "111100" * c:
            assert z % 2 == int(bit)
            z = (3*z + 1) // 2 if bit == "1" else z // 2
        assert z == Fraction(81**c * (17*x+65) - 65*64**c, 17*64**c)
        bases.append(str(x))
    return bases


def center_cycles():
    states = {(Fraction(2135, 2176), 0): ""}
    for _ in range(7):
        nxt = {}
        for (value, odd), word in states.items():
            nxt.setdefault((2*value, odd), word + "E")
            child = (2*value - 1) / 3
            if child.denominator % 3:
                nxt.setdefault((child, odd+1), word + "O")
        states = nxt
    assert len(states) == 16
    result = []
    for (value, odd), word in sorted(states.items()):
        assert value.denominator == 17
        seen, sequence = {}, []
        num = value.numerator
        while num not in seen and len(sequence) < 10000:
            seen[num] = len(sequence)
            sequence.append(num)
            num = num//2 if num % 2 == 0 else (3*num + 17)//2
        assert num in seen
        cycle = sequence[seen[num]:]
        result.append({
            "word": word, "center": str(value), "odd_count": odd,
            "preperiod": seen[num], "period": len(cycle),
            "cycle_odd_count": sum(x % 2 for x in cycle),
            "cycle_numerators_over_17": cycle,
        })
    periodic = [
        (row["center"], row["period"], row["cycle_odd_count"])
        for row in result if row["preperiod"] == 0
    ]
    assert periodic == [("-65/17", 6, 4), ("1/17", 7, 2), ("71/17", 31, 18)]
    return result


def main():
    coarse = explore(-65, 17)
    assert coarse["terminal_s_records"] == 1999
    assert coarse["retained_states_at_final_length"] == 8912
    assert not coarse["contracting_records"]
    assert {r["word"] for r in coarse["equality_records"]} == {
        "EEOOOO" * c for c in range(1, 6)
    }
    expected = [(8846, 1991), (8905, 1983), (8907, 2002), (8911, 1998), (8912, 1999)]
    refined = []
    center = Fraction(20)
    for c, (states, terminals) in enumerate(expected, 1):
        center = (81*center + 65)/64
        row = explore(center.numerator, center.denominator, c)
        assert row["retained_states_at_final_length"] == states
        assert row["terminal_s_records"] == terminals
        assert not row["contracting_records"]
        assert all(e["terminal_center"] == "20" and e["word"] == "EEOOOO"*c
                   for e in row["equality_records"])
        row["least_actual_annulus_sources"] = actual_source_bases(c)
        row["intercept_checks_reached"] = 0
        refined.append(row)
    paths = [
        Path(__file__).resolve(),
        ROOT / "research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md",
        ROOT / "research_directions/recursive-sufficient-set-2026-12-08/global/EXACT_SOURCE_COVERAGE.md",
    ]
    receipt = {
        "date": "2026-12-09",
        "baseline": "4bab7cae93b9d7c131695c373714846a388629e5",
        "status": "Exact bounded nonfindings; no uniform merger or impossibility theorem",
        "method": "Fixed-denominator integer-numerator search, deduplicated by state and odd count",
        "coarse": coarse, "refined": refined, "center_cycles": center_cycles(),
        "source_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths},
    }
    target = HERE / "bounded_center_probe.json"
    target.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({
        "receipt": str(target.relative_to(ROOT)),
        "coarse_terminal_records": coarse["terminal_s_records"],
        "refined_terminal_records": [r["terminal_s_records"] for r in refined],
        "contracting_records": 0,
        "actual_crt_sources_replayed": 10,
        "periodic_seven_step_centers": 3,
    }))


if __name__ == "__main__":
    main()
