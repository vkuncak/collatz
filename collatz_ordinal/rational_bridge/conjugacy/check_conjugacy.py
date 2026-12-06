"""Exact finite checks for the rational/2-adic Collatz bridge.

All rational-code inversions terminate by a finite shift-state argument.
No routine here assumes general rational Collatz orbits are periodic.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path


def parity(x: Fraction) -> int:
    assert x.denominator & 1
    return x.numerator & 1


def collatz(x: Fraction) -> Fraction:
    return (3 * x + 1) / 2 if parity(x) else x / 2


def shift(q: Fraction) -> Fraction:
    return (q - parity(q)) / 2


def affine(bits: tuple[int, ...]) -> tuple[int, int, int]:
    a, d, b = 1, 1, 0
    for bit in bits:
        if bit:
            a, b = 3 * a, 3 * b + d
        d *= 2
    return a, d, b


def word_integer(bits: tuple[int, ...]) -> int:
    return sum(bit << i for i, bit in enumerate(bits))


def shift_lasso(q: Fraction) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Compute the eventually periodic binary expansion of a rational code."""
    a, b = q.numerator, q.denominator
    assert b & 1
    # Outside [-b,0], the integer distance to that interval strictly drops.
    # Inside it there are only b+1 states, so this is a proved finite budget.
    distance = max(a, -b - a, 0)
    budget = distance + b + 2
    seen: dict[int, int] = {}
    bits: list[int] = []
    for _ in range(budget):
        if a in seen:
            at = seen[a]
            prefix, period = tuple(bits[:at]), tuple(bits[at:])
            reconstructed = Fraction(word_integer(prefix)) + \
                (1 << len(prefix)) * Fraction(word_integer(period), 1 - (1 << len(period)))
            assert reconstructed == q
            return prefix, period
        seen[a] = len(bits)
        bit = a & 1
        bits.append(bit)
        a = (a - b * bit) // 2
    raise AssertionError("proved rational-shift budget exhausted")


def phi_rational(q: Fraction) -> Fraction:
    """Compute Phi(q), for an ordinary rational q of odd denominator."""
    prefix, period = shift_lasso(q)
    a, d, b = affine(period)
    center = Fraction(b, d - a)
    pa, pd, pb = affine(prefix)
    x = (pd * center - pb) / pa
    assert x.denominator & 1
    return x


def rational_mod(x: Fraction, precision: int) -> int:
    modulus = 1 << precision
    return (x.numerator * pow(x.denominator, -1, modulus)) % modulus


def phi_series_mod(q: Fraction, precision: int) -> int:
    """Independent truncated inverse-series evaluation modulo 2^precision."""
    modulus = 1 << precision
    digits = rational_mod(q, precision)
    inverse_three = pow(3, -1, modulus)
    coefficient = inverse_three
    total = 0
    for position in range(precision):
        if digits >> position & 1:
            total -= (1 << position) * coefficient
            coefficient = coefficient * inverse_three % modulus
    return total % modulus


def q_of_stopped_integer(n: int, budget: int = 10000) -> tuple[Fraction, int]:
    assert n > 0
    value, prefix = n, 0
    for t in range(budget + 1):
        if value == 1:
            return Fraction(prefix) - Fraction(1 << t, 3), t
        if t == budget:
            break
        bit = value & 1
        prefix += bit << t
        value = (3 * value + 1) // 2 if bit else value // 2
    raise RuntimeError("finite validation budget exhausted; no global claim")


def generator_g(b: int) -> tuple[Fraction, tuple[int, ...]]:
    """Independently total rational generator indexed by positive 3-units."""
    assert b > 0 and b % 3
    labels = []
    current = b
    while current != 1:
        bit = current & 1
        child = (current + 3) // 2 if bit else current // 2
        assert 0 < child < current and child % 3
        labels.append(bit)
        current = child
    value = Fraction(1)
    for bit in reversed(labels):
        value = (2 * value - 1) / 3 if bit else 2 * value
        assert value.denominator & 1
    return value, tuple(labels)


def clear_three_denominator(a: int, m: int) -> tuple[int, int]:
    assert a > 0 and m >= 0
    steps = 0
    while m:
        old_value, old_rank = Fraction(a, 3 ** m), a + 3 ** m
        odd = a & 1
        if odd:
            a, m = (a + 3 ** (m - 1)) // 2, m - 1
        else:
            a //= 2
        new_rank = a + 3 ** m
        assert Fraction(a, 3 ** m) == collatz(old_value)
        assert new_rank < old_rank
        if odd:
            assert 2 * new_rank == old_rank
        steps += 1
    return a, steps


def logs_two_mod_three_power(s: int) -> dict[int, int]:
    assert s >= 1
    modulus, order = 3 ** s, 2 * 3 ** (s - 1)
    result = {}
    residue = 1
    for exponent in range(order):
        assert residue not in result
        result[residue] = exponent
        residue = residue * 2 % modulus
    assert residue == 1 and len(result) == order
    return result


def convergent_extension(bits: tuple[int, ...], logs: dict[int, dict[int, int]],
                         extra_periods: int = 0) -> tuple[int, int]:
    """Return (n,h) with n>2^k and exact stopped parity word bits+0^h."""
    a, d, b = affine(bits)
    k, s = len(bits), sum(bits)
    if s == 0:
        h, order = 2, 1
    else:
        assert b % 3 != 0
        order = 2 * 3 ** (s - 1)
        h = (logs[s][b % a] - k) % order
    # This bound guarantees 2^(k+h) > b+a*2^k, hence n>2^k.
    minimum_h = max(2, (b + a * d).bit_length() - k)
    if h < minimum_h:
        h += ((minimum_h - h + order - 1) // order) * order
    h += extra_periods * order
    numerator = (1 << (k + h)) - b
    assert numerator % a == 0
    n = numerator // a
    assert n > d
    return n, h


def main():
    rational_codes = sorted({Fraction(a, b) for b in range(1, 32, 2) for a in range(-64, 65)})
    for q in rational_codes:
        x = phi_rational(q)
        assert collatz(x) == phi_rational(shift(q))
        assert rational_mod(x, 64) == phi_series_mod(q, 64)
        prefix, period = shift_lasso(q)
        actual_x, actual_q = x, q
        for _ in range(len(prefix) + 3 * len(period)):
            assert parity(actual_x) == parity(actual_q)
            actual_x, actual_q = collatz(actual_x), shift(actual_q)

    integer_checks = 0
    examples = []
    for n in range(1, 1025):
        q, t = q_of_stopped_integer(n)
        assert q.denominator == 3 and q < 0 and phi_rational(q) == n
        integer_checks += 1
        if n in (1, 2, 3, 7, 27, 703):
            examples.append({"n": n, "first_hit_one": t, "Q_n": str(q)})

    # Check the converse target on many rational codes a/3.  Positive
    # integer images must reach1; noninteger or nonpositive images remain
    # outside this specifically positive-integer conclusion.
    positive_images = 0
    for a in range(-1000, 1001):
        q = Fraction(a, 3)
        x = phi_rational(q)
        if x.denominator == 1 and x > 0:
            actual_q, _ = q_of_stopped_integer(x.numerator)
            assert actual_q == q and q.denominator == 3 and q < 0
            positive_images += 1

    generator_checks = 0
    generator_examples = []
    for b in range(1, 10001):
        if b % 3 == 0:
            continue
        value, labels = generator_g(b)
        assert value == phi_rational(Fraction(-b, 3))
        direct = value
        for bit in labels:
            assert direct != 1 and parity(direct) == bit
            direct = collatz(direct)
        assert direct == 1
        generator_checks += 1
        if b in (1, 2, 5, 7, 11, 13, 19, 23, 1595):
            generator_examples.append({"b": b, "G_b": str(value), "first_hit_one": len(labels)})

    clearing_checks, max_clearing_steps = 0, 0
    for m in range(1, 9):
        for a in range(1, 512):
            integer, steps = clear_three_denominator(a, m)
            assert integer > 0
            clearing_checks += 1
            max_clearing_steps = max(max_clearing_steps, steps)

    maximum_word_length = 10
    logs = {s: logs_two_mod_three_power(s) for s in range(1, maximum_word_length + 1)}
    word_checks, max_h, max_bits = 0, 0, 0
    sample_extensions = []
    for k in range(1, maximum_word_length + 1):
        for code in range(1 << k):
            bits = tuple((code >> j) & 1 for j in range(k))
            n, h = convergent_extension(bits, logs)
            actual = n
            for bit in bits:
                assert actual > 1 and actual & 1 == bit
                actual = (3 * actual + 1) // 2 if bit else actual // 2
            assert actual == 1 << h
            # Exact power-of-two tail has h even steps and first reaches1 then.
            if h <= 128:
                for _ in range(h):
                    assert actual > 1 and actual % 2 == 0
                    actual //= 2
                assert actual == 1
            word_checks += 1
            max_h, max_bits = max(max_h, h), max(max_bits, n.bit_length())
            if "".join(map(str, bits)) in ("1", "11", "110", "1110", "11010"):
                sample_extensions.append({"prefix": "".join(map(str, bits)), "n": str(n),
                                          "tail_even_steps": h, "total_steps": k + h})

    record = {
        "status": "passed",
        "arithmetic": "exact integer and Fraction only; no floating point",
        "rational_code_count": len(rational_codes),
        "inverse_series_modulus_bits": 64,
        "positive_integer_denominator_three_checks": integer_checks,
        "positive_integer_images_among_a_over_3_minus1000_to1000": positive_images,
        "total_rational_generator_indices_checked": generator_checks,
        "generator_examples": generator_examples,
        "ternary_denominator_clearing_traces": clearing_checks,
        "maximum_clearing_steps_in_checks": max_clearing_steps,
        "integer_examples": examples,
        "rational_cycle_example": {"parity_code": "-1/5", "Phi": "5/7",
                                   "cycle": ["5/7", "11/7", "20/7", "10/7"]},
        "convergent_extension_word_checks": word_checks,
        "maximum_word_length": maximum_word_length,
        "largest_even_tail": max_h,
        "largest_constructed_start_bits": max_bits,
        "extension_examples": sample_extensions,
        "scope": "finite checks of proved identities; no universal Collatz or rational-periodicity proof"
    }
    path = Path(__file__).with_name("checks.json")
    path.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
