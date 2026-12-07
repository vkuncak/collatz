#!/usr/bin/env python3
"""Independent exact controls for the actual-parity forward reductions."""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


def endpoint_bound(ell):
    return (Fraction(81, 1024)*Fraction(243, 256)**ell
            +Fraction(3, 4)*Fraction(27, 32)**ell
            +Fraction(87, 1024)*Fraction(27, 256)**ell)


def finite_crossing_budget(r):
    L = 2*3**r+1
    N = 2**L-1
    power, largest_threshold, record = 1, Fraction(0), 0
    for s in range(1, 4*L+1):
        power *= 3
        t = power.bit_length()
        threshold = Fraction(s*(power//3), 2**t-power)
        assert N > threshold
        if threshold > largest_threshold:
            largest_threshold, record = threshold, s
    return {"r": r, "L": L, "odd_count_budget": 4*L,
            "maximizing_odd_count": record,
            "maximum_threshold_numerator": str(largest_threshold.numerator),
            "maximum_threshold_denominator": str(largest_threshold.denominator)}


def actual_control(r):
    L = 2*3**r+1
    N = 2**L-1
    c = 29 if r % 2 else 13
    state, power, odd_count, t = N, 1, 0, 0
    first_crossing = None
    prefix_bits = []
    for _ in range(L+6):
        bit = state % 2
        prefix_bits.append(bit)
        odd_count += bit
        if bit:
            power *= 3
        state = step(state)
        t += 1
        assert power.bit_length() > t
    expected_suffix = "010001" if r % 2 else "010010"
    assert prefix_bits == [1]*L + [int(x) for x in expected_suffix]
    H = (3**(L+2)+c)//64
    assert state == H
    assert odd_count == L+2
    tail_bits, tail_odds, count_at_3L = [], 0, None
    for q in range(1, 4*L+1):
        bit = state % 2
        tail_bits.append(bit)
        tail_odds += bit
        odd_count += bit
        if bit:
            power *= 3
        state = step(state)
        t += 1
        if first_crossing is None and power.bit_length() <= t:
            assert state < N
            first_crossing = {"t": t, "odd_count": odd_count,
                              "tail_length": q}
        if q == 3*L:
            count_at_3L = tail_odds
            if tail_odds <= (3*L-1)//2:
                assert state < N
                if r >= 2:
                    assert state+1 < 2**(L-2)
    assert tail_odds <= (17*L)//8
    assert first_crossing is not None
    return {"r": r, "L": L,
            "tail_odds_at_3L": count_at_3L,
            "half_balance_limit_at_3L": (3*L-1)//2,
            "tail_odds_at_4L": tail_odds,
            "four_L_limit": (17*L)//8,
            "first_coefficient_crossing": first_crossing,
            "tail_sha256": sha256(bytes(tail_bits)).hexdigest()}


def affine(word):
    A, beta = 1, 0
    for t, bit in enumerate(word):
        if bit == "1":
            A *= 3
            beta = 3*beta+2**t
    return A, beta


def repetition_controls():
    words = ["110", "1110", "11110", "111010", "1110110"]
    checks, largest = 0, {"copies": -1}
    for word in words:
        p = len(word)
        A, beta = affine(word)
        D = A-2**p
        assert D > 0 and beta > 0
        for r in range(1, 65):
            c = 29 if r % 2 else 13
            exponent = 2*3**r+3
            precision = 32
            while True:
                modulus = 2**precision
                H = ((pow(3, exponent, 2**(precision+6))+c)//64) % modulus
                residue = (D*H+beta) % modulus
                if residue:
                    break
                precision *= 2
            valuation = (residue & -residue).bit_length()-1
            copies = valuation//p
            replay_bits = (copies+1)*p
            H = ((pow(3, exponent, 2**(replay_bits+6))+c)//64) % 2**replay_bits
            state = H or 2**replay_bits
            observed = ""
            for _ in range(replay_bits):
                observed += str(state % 2)
                state = step(state)
            assert observed[:copies*p] == word*copies
            assert observed[copies*p:] != word
            checks += 1
            if copies > largest["copies"]:
                largest = {"r": r, "word": word, "copies": copies,
                           "exact_valuation": valuation}
    return {"checks": checks, "r_range": [1, 64], "words": words,
            "largest_repetition_control": largest}


def main():
    assert 3**25 < 2**40
    assert endpoint_bound(3) < Fraction(9, 16)
    assert endpoint_bound(9) < Fraction(1, 4)
    assert 5*(3**9+29*2**7) < 6*3**9
    assert 3*(2**163-1) > 2**44*163**15
    assert 164**15 < 2*163**15
    pump_constant = 22000*41**6*16
    assert pump_constant*9 < 2*10**16
    controls = [actual_control(r) for r in range(1, 9)]
    assert controls[5]["tail_odds_at_3L"] > controls[5]["half_balance_limit_at_3L"]
    receipt = {
        "scope": "Conditional forward reduction, uniform repetition bound, and exact finite controls; no all-r parity-balance theorem.",
        "four_L_power_comparison": {"three_power_25": 3**25,
                                     "two_power_40": 2**40},
        "Rhin_large_L_base": 163,
        "Rhin_base_margin": str(3*(2**163-1)-2**44*163**15),
        "Rhin_monotonicity_margin": str(2*163**15-164**15),
        "finite_crossing_budgets": [finite_crossing_budget(r) for r in (2, 3)],
        "actual_controls": controls,
        "pump_Yu_integer_majorant": pump_constant,
        "uniform_repetition_majorant": pump_constant*9,
        "repetition_controls": repetition_controls(),
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    Path(__file__).with_name("receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
