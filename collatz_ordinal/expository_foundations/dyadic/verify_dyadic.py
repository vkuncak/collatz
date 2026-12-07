#!/usr/bin/env python3
"""Small exact checks for the dyadic background; no Collatz conjecture test.

The finite parity tables are obtained by actual integer trajectories, while
the inverse residues are independently obtained from affine word arithmetic.
Rational binary digits use the shift recurrence, not the Collatz map.
Only Python's standard library is needed.  JSON goes to stdout.
"""

from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path


def parity(x: Fraction) -> int:
    assert x.denominator % 2 == 1
    return x.numerator % 2


def collatz(x: Fraction) -> Fraction:
    return (3 * x + 1) / 2 if parity(x) else x / 2


def shift(x: Fraction) -> Fraction:
    return (x - parity(x)) / 2


def rational_residue(x: Fraction, precision: int) -> int:
    modulus = 1 << precision
    return x.numerator * pow(x.denominator, -1, modulus) % modulus


def v2_integer(n: int) -> int:
    assert n != 0
    n = abs(n)
    return (n & -n).bit_length() - 1


def finite_code(n: int, length: int) -> int:
    code = 0
    for j in range(length):
        bit = n % 2
        code |= bit << j
        n = (3 * n + 1) // 2 if bit else n // 2
    return code


def affine(word: tuple[int, ...]) -> tuple[int, int]:
    odd_count = 0
    beta = 0
    for j, bit in enumerate(word):
        if bit:
            beta = 3 * beta + (1 << j)
            odd_count += 1
    return odd_count, beta


def eventual_digits(x: Fraction) -> tuple[str, str]:
    """Detect the binary expansion's eventual period by a finite shift orbit."""
    seen: dict[Fraction, int] = {}
    bits: list[str] = []
    while x not in seen:
        seen[x] = len(bits)
        bits.append(str(parity(x)))
        x = shift(x)
        assert len(bits) <= 1024  # Explicit cap for these finite controls.
    cut = seen[x]
    return "".join(bits[:cut]), "".join(bits[cut:])


def value_of_eventual_digits(prefix: str, period: str) -> Fraction:
    def value(bits: str) -> int:
        return sum(int(bit) << j for j, bit in enumerate(bits))

    return Fraction(value(prefix)) + Fraction(
        (1 << len(prefix)) * value(period), 1 - (1 << len(period))
    )


def encode(bits: tuple[int, ...]) -> int:
    return sum(bit << j for j, bit in enumerate(bits))


def main() -> None:
    denominator_checks = 0
    for b in range(1, 64, 2):
        for a in range(-128, 129):
            if gcd(a, b) != 1:
                continue
            x = Fraction(a, b)
            y = collatz(x)
            expected = b if a % 2 == 0 else b // gcd(b, 3)
            assert y.denominator == expected
            denominator_checks += 1

    levels = []
    cylinder_checks = 0
    inverse_series_checks = 0
    for length in range(1, 11):
        modulus = 1 << length
        # Forward map is obtained solely by actual shortcut iteration.
        codes = [finite_code(n, length) for n in range(modulus)]
        assert sorted(codes) == list(range(modulus))
        for word in product((0, 1), repeat=length):
            odd_count, beta = affine(word)
            source = (-beta * pow(3**odd_count, -1, modulus)) % modulus
            assert codes[source] == encode(word)
            assert finite_code(source + modulus, length) == encode(word)
            assert finite_code(source - modulus, length) == encode(word)
            cylinder_checks += 1
            inverse_sum = Fraction(0)
            one_index = 0
            for position, bit in enumerate(word):
                if bit:
                    inverse_sum -= Fraction(1 << position, 3 ** (one_index + 1))
                    one_index += 1
            assert rational_residue(inverse_sum, length) == source
            assert inverse_sum == -Fraction(beta, 3**odd_count)
            inverse_series_checks += 1
        digest = sha256(json.dumps(codes, separators=(",", ":")).encode()).hexdigest()
        levels.append({"bits": length, "classes": modulus, "forward_codes_sha256": digest})

    isometry_checks = 0
    isometry_codes = [finite_code(n, 8) for n in range(256)]
    for x in range(256):
        for y in range(x):
            assert v2_integer(x - y) == v2_integer(isometry_codes[x] - isometry_codes[y])
            isometry_checks += 1

    binary_examples = []
    for x in (Fraction(-1), Fraction(-1, 3), Fraction(1, 3), Fraction(1, 5),
              Fraction(3), Fraction(7, 3), Fraction(-1, 81)):
        prefix, period = eventual_digits(x)
        assert value_of_eventual_digits(prefix, period) == x
        binary_examples.append({"value": str(x), "prefix": prefix, "period": period})

    periodic_controls = []
    for word, expected_source in (((1, 0), Fraction(1)),
                                  ((1, 0, 0), Fraction(1, 5)),
                                  ((1,), Fraction(-1)),
                                  ((0,), Fraction(0))):
        odd_count, beta = affine(word)
        source = Fraction(beta, (1 << len(word)) - 3**odd_count)
        assert source == expected_source
        state = source
        states = []
        for bit in word:
            assert parity(state) == bit
            states.append(str(state))
            state = collatz(state)
        assert state == source
        code = Fraction(encode(word), 1 - (1 << len(word)))
        periodic_controls.append({"word": "".join(map(str, word)),
                                  "source": str(source), "code": str(code),
                                  "states": states})

    clearing = [Fraction(1, 9)]
    for _ in range(3):
        clearing.append(collatz(clearing[-1]))
    assert clearing == [Fraction(1, 9), Fraction(2, 3), Fraction(1, 3), Fraction(1)]

    target_rows = []
    state = Fraction(3)
    rho = Fraction(1)
    z = Fraction(0)
    for step in range(5):
        assert state == (3 + z) / rho
        score = rho - z / 3
        target_rows.append({"step": step, "state": str(state), "rho": str(rho),
                            "z": str(z), "score": str(score)})
        assert (state < 3) == (score > 1)
        if parity(state):
            z += rho / 3
            rho *= Fraction(2, 3)
        else:
            rho *= 2
        state = collatz(state)
    assert [row["score"] for row in target_rows] == ["1", "5/9", "7/27", "19/27", "43/27"]

    terminating_codes = []
    for initial, expected_index in ((3, 23), (5, 13)):
        x = Fraction(initial)
        prefix = 0
        time = 0
        while x != 1:
            prefix |= parity(x) << time
            x = collatz(x)
            time += 1
            assert time < 32
        code = Fraction(prefix) - Fraction(1 << time, 3)
        assert -3 * code == expected_index
        terminating_codes.append({"input": initial, "first_hit": time,
                                  "Q": str(code), "generator_index": expected_index})

    receipt = {
        "status": "passed",
        "scope": "Finite controls for classical exposition; no universal orbit or rationality claim.",
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "denominator_checks": denominator_checks,
        "denominator_range": {"numerators": [-128, 128], "positive_odd_denominators": [1, 63], "reduced_only": True},
        "finite_cylinder_checks": cylinder_checks,
        "inverse_series_checks": inverse_series_checks,
        "finite_levels": levels,
        "isometry_pair_checks": isometry_checks,
        "binary_digit_convention": "least significant digit first",
        "binary_expansion_examples": binary_examples,
        "periodic_orbit_examples": periodic_controls,
        "denominator_clearing_example": list(map(str, clearing)),
        "target_score_example": target_rows,
        "terminating_codes": terminating_codes,
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
