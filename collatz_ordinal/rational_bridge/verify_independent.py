"""Independent exact checks of the rational bridge; imports no component code.

The general results are proved in the accompanying notes. This file checks
their algebra, parity guards, and concrete constructions by different routes.
"""

from fractions import Fraction
from math import comb, gcd
from pathlib import Path
import json


def c(x):
    x = Fraction(x)
    assert x.denominator % 2
    return (3 * x + 1) / 2 if x.numerator % 2 else x / 2


def h(b):
    assert b > 1 and b % 3
    result = (b + 3) // 2 if b % 2 else b // 2
    assert 0 < result < b and result % 3
    return result


def g(b):
    """Evaluate the total rational recursion by a stack, not rational Q inversion."""
    assert b > 0 and b % 3
    path = []
    while b != 1:
        path.append(b % 2)
        b = h(b)
    x = Fraction(1)
    for odd in reversed(path):
        x = (2 * x - 1) / 3 if odd else 2 * x
    return x


def power_of_three(q):
    while q % 3 == 0:
        q //= 3
    return q == 1


def first_hit_code(n):
    value, code, t = n, 0, 0
    while value != 1:
        assert t < 10000, "Only a finite validation batch is intended"
        odd = value % 2
        code += odd << t
        value = (3 * value + 1) // 2 if odd else value // 2
        t += 1
    return (1 << t) - 3 * code, t


def product(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def main():
    counts = {}
    # Reduced denominator behavior, checked directly using Fraction reduction.
    denominator_checks = 0
    for q in range(1, 100, 2):
        for p in range(-80, 81):
            if not p or gcd(p, q) != 1:
                continue
            x = Fraction(p, q)
            expected = q // 3 if p % 2 and q % 3 == 0 else q
            assert c(x).denominator == expected
            denominator_checks += 1
    counts['reduced_denominator_steps'] = denominator_checks

    # The independently terminating G recursion and its actual rational guards.
    rank_checks = 0
    for b in range(1, 8193):
        if b % 3 == 0:
            continue
        x = g(b)
        assert power_of_three(x.denominator)
        assert x.numerator % 2 == b % 2
        if b > 1:
            assert c(x) == g(h(b))
        else:
            assert x == 1
        rank_checks += 1
    counts['total_rational_recursion_arguments'] = rank_checks

    for n in range(1, 1025):
        b, _ = first_hit_code(n)
        assert b > 0 and b % 3 and g(b) == n
    counts['independent_integer_image_reconstructions'] = 1024

    # A rank for clearing powers of three from positive rational denominators.
    clearing_steps = 0
    for m0 in range(1, 9):
        for a0 in range(1, 65):
            a, m, x = a0, m0, Fraction(a0, 3 ** m0)
            while m:
                old_rank = a + 3 ** m
                old_a = a
                x = c(x)
                if a % 2:
                    a, m = (a + 3 ** (m - 1)) // 2, m - 1
                    assert 2 * (a + 3 ** m) == old_rank
                else:
                    a //= 2
                    assert old_rank - (a + 3 ** m) == old_a // 2
                assert a > 0 and a + 3 ** m < old_rank
                assert x == Fraction(a, 3 ** m)
                clearing_steps += 1
            assert x.denominator == 1 and x > 0
    counts['denominator_clearing_rank_steps'] = clearing_steps

    # Compose affine maps over Fraction, independently of integer-coefficient
    # generators. Every nonempty word must give its own rational periodic point.
    word_checks = 0
    for k in range(1, 12):
        for code in range(1 << k):
            bits = [(code >> i) & 1 for i in range(k)]
            a, b = Fraction(1), Fraction(0)
            for odd in bits:
                multiplier = Fraction(3 if odd else 1, 2)
                a, b = multiplier * a, multiplier * b + Fraction(odd, 2)
            assert a != 1
            x = b / (1 - a)
            assert gcd(x.denominator, 6) == 1
            value = x
            for odd in bits:
                assert value.numerator % 2 == odd
                value = c(value)
            assert value == x
            word_checks += 1
    counts['rational_period_words'] = word_checks

    # Symbolic verification of the sixth-power telescoping inequality.
    rhs = [0] * 8
    rhs[6] = rhs[7] = 3 ** 6
    lhs = product([comb(6, j) * 3 ** j for j in range(7)], [-1, 1])
    coefficients = [x - y for x, y in zip(rhs, lhs)]
    assert coefficients == [1, 17, 117, 405, 675, 243, 0, 0]

    prefix_checks = 0
    for n in range(3, 1025, 2):
        value, k, s, odd_seen = n, 0, 0, set()
        while True:
            odd = value % 2
            if odd:
                if value in odd_seen:
                    break
                odd_seen.add(value)
                s += 1
            value = (3 * value + 1) // 2 if odd else value // 2
            k += 1
            if value < n:
                break
            assert (n - 1) * 2 ** (6 * k) < (n + 2 * s - 1) * 3 ** (6 * s)
            prefix_checks += 1
            assert k < 10000
    counts['distinct_odd_no_descent_prefixes'] = prefix_checks

    # Replay every stored same-residue obstruction witness without importing
    # the construction. These witnesses support the rational-rank barrier.
    other = Path(__file__).parent / 'rational_dynamics/verification.json'
    stored = json.loads(other.read_text())
    witness_checks = 0
    for witness in stored['same_residue_witnesses']:
        m = witness['modulus']
        lower = int(witness['lower_bound'])
        start = int(witness['contracting_input_hex'], 16)
        end = int(witness['contracting_endpoint_hex'], 16)
        value = start
        for bit in witness['contracting_word']:
            assert value > 1 and value % 2 == int(bit)
            value = (3 * value + 1) // 2 if int(bit) else value // 2
        assert value == end and lower < end < start
        assert start % m == end % m == (m - 1) % m
        start = int(witness['expanding_input_hex'], 16)
        end = int(witness['expanding_endpoint_hex'], 16)
        assert start % 2 == 1 and (3 * start + 1) // 2 == end
        assert lower < start < end and start % m == end % m == (m - 1) % m
        witness_checks += 1
    counts['independent_same_residue_witness_replays'] = witness_checks

    examples = {str(b): str(g(b)) for b in [1, 2, 5, 7, 11, 13, 19, 23, 1595]}
    result = {
        'status': 'passed',
        'component_code_imported': False,
        'arithmetic': 'Python integer and Fraction only',
        'checks': counts,
        'G_examples': examples,
        'sixth_power_polynomial_coefficients_ascending': coefficients,
        'scope': 'Independent finite checks of algebra and witnesses; the general statements rely on their written proofs. No universal termination or image-coverage claim.'
    }
    Path(__file__).with_name('independent_verification.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
