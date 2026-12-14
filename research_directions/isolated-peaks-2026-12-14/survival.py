"""Exact rise-count weights of the winning paths. No simulation."""
from collections import Counter
from fractions import Fraction
from word_selection import winning_layers, step


def column_square(n):
    total = 0
    for x in range(1 << n):
        for _ in range(n):
            x = step(x)
        total += x*x
    return total


def table():
    print("time |  p=1/2   |  p=3/5   |  p=2/3   |  p=9/10  | winning / all squares")
    biases = (Fraction(1, 2), Fraction(3, 5), Fraction(2, 3), Fraction(9, 10))
    previous = [Fraction(1)] * len(biases)
    for n, rows in winning_layers(depth=22, cross_check=12):
        assert len({y for h, y in rows}) == len(rows)
        counts = Counter(h for h, y in rows)
        masses = [
            sum(c * p**h * (1-p)**(n-h) for h, c in counts.items())
            for p in biases
        ]
        assert all(a >= b for a, b in zip(previous, masses))
        previous = masses
        total = sum(y*y for h, y in rows)
        assert total < masses[-1]*10**n
        assert masses[-1] > Fraction(1, 80)
        ratio = ""
        if n <= 12:
            full = column_square(n)
            assert total <= full
            ratio = f" | {total}/{full}"
        print(f"{n:4} | " + " | ".join(f"{float(x):.6f}" for x in masses) + ratio)


if __name__ == "__main__":
    table()
