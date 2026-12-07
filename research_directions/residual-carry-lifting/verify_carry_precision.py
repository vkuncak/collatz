#!/usr/bin/env python3
"""Exact finite controls for CARRY_PRECISION_AND_FINITE_LIFTING.md."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import json


def compositions(s, n):
    if n == 1:
        yield (s,)
    else:
        for first in range(1, s - n + 2):
            for rest in compositions(s - first, n - 1):
                yield (first,) + rest


def affine(word):
    total = 0
    numerator = 0
    for a in word:
        numerator = 3 * numerator + 2**total
        total += a
    return total, numerator


def mod_rational(value, modulus):
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def ceil_fraction(value):
    return -((-value.numerator) // value.denominator)


def first_odd_above(value):
    floor = value.numerator // value.denominator
    candidate = floor + 1
    return candidate if candidate % 2 else candidate + 1


def actual_word(z, word):
    states = [z]
    for a in word:
        dividend = 3 * states[-1] + 1
        assert dividend % (2**a) == 0
        state = dividend // (2**a)
        assert state % 2 == 1
        states.append(state)
    return states


counts = {
    "words": 0,
    "suffix_residues": 0,
    "source_grid_equivalences": 0,
    "crt_lattice_checks": 0,
    "backward_exact_lifts": 0,
    "actual_carry_recoveries": 0,
    "sharp_countermodels": 0,
}

for n in range(1, 6):
    for s in range(n, 11):
        for word in compositions(s, n):
            counts["words"] += 1
            _, numerator = affine(word)
            period = 2 ** (s + 1)
            representative = (
                pow(3**n, -1, period) * (2**s - numerator)
            ) % period
            assert representative % 2 == 1
            offset = Fraction(numerator, 2**s)
            multiplier = Fraction(3**n, 2**s)

            for z in (1, 3, 7, 17, representative, representative + period):
                endpoint = multiplier * z + offset
                for k in range(1, n + 1):
                    v, suffix_numerator = affine(word[-k:])
                    suffix_offset = Fraction(suffix_numerator, 2**v)
                    modulus = 3**k
                    residue = mod_rational(suffix_offset, modulus)
                    assert mod_rational(endpoint, modulus) == residue
                    counts["suffix_residues"] += 1
                for h in range(1, s + 1):
                    q = 2 ** (s - h)
                    source_match = (z - representative) % (2**h) == 0
                    assert source_match == ((q * endpoint).denominator == 1)
                    counts["source_grid_equivalences"] += 1
                    if not source_match:
                        continue
                    for k in range(1, n + 1):
                        modulus = 3**k
                        residue = mod_rational(endpoint, modulus)
                        odd_candidate = residue if residue % 2 else residue + modulus
                        for shift in (-2, 0, 2):
                            y = odd_candidate + shift * modulus
                            spacing = Fraction(modulus, q)
                            difference = endpoint - y
                            assert (difference / spacing).denominator == 1
                            if abs(difference) < spacing:
                                assert endpoint == y
                            counts["crt_lattice_checks"] += 1

            for k in range(1, n + 1):
                v, suffix_numerator = affine(word[-k:])
                suffix_offset = Fraction(suffix_numerator, 2**v)
                modulus = 3**k
                residue = mod_rational(suffix_offset, modulus)
                y = residue if residue % 2 else residue + modulus
                y += 4 * modulus
                assert y > suffix_offset
                predecessor = Fraction(2**v * y - suffix_numerator, 3**k)
                assert predecessor.denominator == 1 and predecessor.numerator % 2 == 1
                states = actual_word(predecessor.numerator, word[-k:])
                assert states[-1] == y
                counts["backward_exact_lifts"] += 1

            for lift in (0, 1, 2):
                z = representative + lift * period
                states = actual_word(z, word)
                target = min(states)
                base = multiplier * z
                next_odd = first_odd_above(base)
                delta = next_odd - base
                carry = (offset - delta) / 2
                assert carry.denominator == 1 and carry >= 0
                upper_offset = base * ((1 + Fraction(1, 3 * target)) ** n - 1)
                assert offset <= upper_offset
                lower = max(0, ceil_fraction(Fraction(target - next_odd, 2)))
                upper = (upper_offset - delta) // 2
                assert lower <= carry <= upper
                cardinality = upper - lower + 1
                for k in range(1, n + 1):
                    modulus = 3**k
                    if modulus < cardinality:
                        continue
                    v, suffix_numerator = affine(word[-k:])
                    residue = mod_rational(Fraction(suffix_numerator, 2**v), modulus)
                    digit = (
                        pow(2, -1, modulus) * (residue - next_odd - 2 * lower)
                    ) % modulus
                    recovered = lower + digit
                    assert recovered == carry
                    counts["actual_carry_recoveries"] += 1

examples = []
for n in range(4, 81):
    for h in range(1, min(10, 2 * n - 1) + 1):
        multiplier = Fraction(3, 4) ** n
        if (1 + 2**h) * multiplier >= 1:
            continue
        s = 2 * n
        representative_lift = 1 + 2 ** (2 * n + 1)
        z = representative_lift + 2**h
        target = 1 + 2 * 3**n
        offset = 1 - multiplier
        endpoint = multiplier * z + offset
        epsilon = 2**h * multiplier
        assert (z - 1) % (2**h) == 0
        assert endpoint == target + epsilon
        assert endpoint.denominator > 1
        assert mod_rational(endpoint, 3**n) == target % (3**n)
        assert epsilon == Fraction(3**n, 2 ** (s - h))
        assert target - 1 < multiplier * z < target
        assert first_odd_above(multiplier * z) == target
        delta = target - multiplier * z
        assert offset - delta == epsilon
        states = [1 + (z - 1) * Fraction(3, 4) ** j for j in range(n + 1)]
        assert all(state >= target for state in states)
        assert actual_word(representative_lift, (2,) * n)[-1] == target
        upper_offset = multiplier * z * ((1 + Fraction(1, 3 * target)) ** n - 1)
        assert delta < offset <= upper_offset
        counts["sharp_countermodels"] += 1
        if (n, h) in {(4, 1), (20, 4), (80, 10)}:
            examples.append({
                "n": n,
                "h": h,
                "source": str(z),
                "target": str(target),
                "formal_endpoint": str(endpoint),
                "gap": str(epsilon),
                "partial_source_filter": True,
                "all_formal_guards": True,
                "full_ternary_residue_matches": True,
                "actual_from_claimed_source": False,
            })

receipt = {
    "status": "passed",
    "scope": "Exact finite arithmetic checks, not a residual-family descent theorem",
    "word_ranges": {"n": [1, 5], "s_max": 10},
    "sharp_example_ranges": {"n": [4, 80], "h_max": 10},
    "counts": counts,
    "examples": examples,
}
destination = Path(__file__).with_name("carry_precision_receipt.json")
destination.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
