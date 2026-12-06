#!/usr/bin/env python3
"""Exact controls for the missing-multiples-of-three product bounds.

This imports no earlier research implementation. The universal assertions
rest on NOTE.md; this script checks algebra, hypotheses and finite examples.
"""

from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent


def parameters(n):
    if type(n) is not int or n < 5 or n % 2 == 0:
        raise ValueError("the retained target must be an odd integer at least five")
    r = {1: 0, 3: 2, 5: 1}[n % 6]
    low = n - r
    return r, low, 2 * low - 3


def admissible_at(n, i):
    parameters(n)
    if type(i) is not int or i < 0:
        raise ValueError("the index must be a nonnegative integer")
    if n % 6 == 1:
        return n + 6 * (i // 2) + 4 * (i % 2)
    if n % 6 == 5:
        return n + 6 * (i // 2) + 2 * (i % 2)
    if i == 0:
        return n
    return n + 2 + 6 * ((i - 1) // 2) + 2 * ((i - 1) % 2)


def factor(n):
    return Fraction(3 * n + 1, 3 * n)


def shortcut(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def odd_step(n):
    value = 3 * n + 1
    e = 0
    while value % 2 == 0:
        value //= 2
        e += 1
    return value, e


def ceiling_fraction(value):
    return -(-value.numerator // value.denominator)


def exact_maximum_for_count(k, s, residue):
    """Largest N in one residue permitted by the exact comparison product.

    None means no target N>=5 in that residue satisfies it. Monotonicity
    holds within a residue because every y_i increases by six with N.
    """
    c = {1: 3, 3: 7, 5: 5}[residue]
    bound = Fraction(c, 2) + Fraction(3 * s * 3 ** (9 * s),
                                    2 ** (9 * k) - 3 ** (9 * s))
    largest = ceiling_fraction(bound) - 1
    largest -= (largest - residue) % 6
    first = {1: 7, 3: 9, 5: 5}[residue]
    if largest < first:
        return None, largest
    target = Fraction(2**k, 3**s)

    def permitted(n):
        product = Fraction(1)
        for i in range(s):
            product *= factor(admissible_at(n, i))
        return target <= product

    lo, hi = -1, (largest - first) // 6 + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if permitted(first + 6 * mid):
            lo = mid
        else:
            hi = mid
    result = None if lo < 0 else first + 6 * lo
    if result is not None:
        assert permitted(result)
    assert not permitted(first if result is None else result + 6)
    return result, largest


def main():
    # Expand both sides independently, with ordinary integer coefficients.
    left = [0] * 11
    left[9], left[10] = 3 * 3**9, 2 * 3**9
    base = [comb(9, i) * 3**i for i in range(10)]
    right = [0] * 11
    for i, value in enumerate(base):
        right[i] -= 3 * value
        right[i + 1] += 2 * value
    polynomial = [a - b for a, b in zip(left, right)]
    assert polynomial == [3, 79, 918, 6156, 26082, 71442,
                          122472, 113724, 19683, 0, 0]
    assert all(value > 0 for value in polynomial[:9])

    list_cases = 0
    product_cases = 0
    for n in range(5, 202, 2):
        _, low, d = parameters(n)
        direct = []
        value = n
        while len(direct) < 32:
            if value == n or value % 3:
                direct.append(value)
            value += 2
        assert direct == [admissible_at(n, i) for i in range(32)]
        list_cases += 1
        exact = Fraction(1)
        unfiltered = Fraction(1)
        for i, value in enumerate(direct):
            assert value >= low + 3 * i
            exact *= factor(value)
            unfiltered *= factor(n + 2 * i)
            assert exact <= unfiltered
            assert exact**9 < Fraction(d + 6 * (i + 1), d)
            product_cases += 1

    prefix_cases = 0
    ninth_improves_sixth = 0
    sixth_improves_ninth = 0
    prefix_starts = 0
    for n in range(5, 4096, 2):
        _, _, d = parameters(n)
        x = n
        s = 0
        odds = set()
        actual_product = Fraction(1)
        exact_product = Fraction(1)
        for k in range(1, 513):
            if x % 2:
                assert x not in odds
                if s:
                    assert x % 3
                odds.add(x)
                actual_product *= factor(x)
                exact_product *= factor(admissible_at(n, s))
                s += 1
            x = shortcut(x)
            if x < n:
                prefix_starts += 1
                break
            rho = Fraction(2**k, 3**s)
            assert Fraction(x, n) == actual_product / rho
            assert rho <= actual_product <= exact_product
            assert exact_product**9 < Fraction(d + 6 * s, d)
            assert d * 2 ** (9 * k) < (d + 6 * s) * 3 ** (9 * s)
            previous = Fraction(n + 2 * s - 1, n - 1)
            current = Fraction(d + 6 * s, d)
            if current**2 < previous**3:
                ninth_improves_sixth += 1
            if previous**3 < current**2:
                sixth_improves_ninth += 1
            prefix_cases += 1
        else:
            raise AssertionError("finite control did not reach first descent")

    global_cases = 0
    retained_cases = 0
    cap_cases = 0
    for n in range(3, 1024, 2):
        states = [n]
        a = Fraction(1)
        maximum = a
        no_descent = True
        for _ in range(256):
            nxt, e = odd_step(states[-1])
            a *= Fraction(3, 2**e)
            if nxt == 1:
                break
            assert nxt not in states
            assert nxt % 3
            states.append(nxt)
            maximum = max(maximum, a)
            no_descent = no_descent and nxt >= n
            t = len(states)
            assert 5 * 3**9 * (3 * t - 2)**9 <= \
                (3 * n + 1)**9 * (6 * t - 7) * maximum**9
            assert 1280 * 3**8 * t**8 < (3 * n + 1)**9 * maximum**9
            global_cases += 1
            if n >= 5 and no_descent:
                _, low, d = parameters(n)
                y = low + 3 * (t - 1)
                assert d * y**9 < n**9 * maximum**9 * (d + 6 * (t - 1))
                assert a**9 > Fraction(d, d + 6 * (t - 1))
                retained_cases += 1
        else:
            raise AssertionError("accelerated finite control did not terminate")

    # Directly execute the finite eighth-root upper-cap alternative.
    for n in [3, 7, 9, 27, 31, 97, 703]:
        for cap in [Fraction(1), Fraction(3, 2), Fraction(3)]:
            threshold = (cap * (3 * n + 1))**9
            t_bound = 2
            while 1280 * 3**8 * t_bound**8 < threshold:
                t_bound += 1
            x, a, seen = n, Fraction(1), set()
            for _ in range(t_bound):
                if x == 1 or x in seen or a > cap:
                    break
                seen.add(x)
                x, e = odd_step(x)
                a *= Fraction(3, 2**e)
            else:
                raise AssertionError("cap alternative did not occur among first T states")
            cap_cases += 1

    comparisons = []
    for k, s in [(2, 1), (8, 5), (27, 17), (65, 41), (485, 306)]:
        by_residue = {}
        for residue in [1, 3, 5]:
            exact, ninth = exact_maximum_for_count(k, s, residue)
            by_residue[str(residue)] = {
                "largest_target_at_least_five_permitted_by_exact_product": exact,
                "largest_residue_integer_permitted_by_ninth_power": ninth,
            }
        comparisons.append({"shortcut_steps": k, "odd_inputs": s,
                            "residue_bounds": by_residue})
    assert [comparisons[2]["residue_bounds"][str(r)]
            ["largest_residue_integer_permitted_by_ninth_power"]
            for r in [1, 3, 5]] == [121, 123, 125]

    invalid = 0
    for n in [True, False, 1, 3, 4, 6, Fraction(7), 7.0]:
        try:
            parameters(n)
        except ValueError:
            invalid += 1
        else:
            raise AssertionError("invalid target accepted")

    receipt = {
        "status": "passed",
        "scope": "exact finite algebra and trajectory controls; paper proofs in NOTE.md; no universal coverage or new formalization",
        "polynomial_coefficients_ascending": polynomial,
        "admissible_list_cases": list_cases,
        "filtered_product_cases": product_cases,
        "first_descent_control_starts": prefix_starts,
        "no_descent_shortcut_prefixes": prefix_cases,
        "ninth_power_stronger_finite_controls": ninth_improves_sixth,
        "sixth_power_stronger_finite_controls": sixth_improves_ninth,
        "global_running_maximum_prefixes": global_cases,
        "retained_target_running_maximum_prefixes": retained_cases,
        "upper_cap_alternative_cases": cap_cases,
        "invalid_target_rejections": invalid,
        "count_pair_comparisons": comparisons,
        "sha256": {name: sha256((HERE / name).read_bytes()).hexdigest()
                   for name in ["NOTE.md", "check_offset.py"]},
    }
    (HERE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: v for k, v in receipt.items()
                      if k not in ["count_pair_comparisons", "sha256"]}, indent=2))


if __name__ == "__main__":
    main()
