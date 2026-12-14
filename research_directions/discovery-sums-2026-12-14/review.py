"""Small independent checks for Chapters 22 and 23. Run with Python 3.10+."""

from fractions import Fraction
from functools import cache


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def walk(x, n):
    h = 0
    for _ in range(n):
        h += x % 2
        x = step(x)
    return x, h


@cache
def best(y, n):
    """Maximum of (2^n times the multiplier, negative start), deadline n."""
    answer = (2**n, -y)
    if n:
        p, v = best(2*y, n-1)
        answer = max(answer, (p, v))
        if y % 3 == 2:
            p, v = best((2*y-1)//3, n-1)
            answer = max(answer, (3*p, v))
    return answer


def compare(n, s):
    prediction = Fraction()
    for i in range(n+1):
        for x in range(2**i):
            y, h = walk(x, i)
            H = 3**h
            if best(y, i) != (H, -x):
                continue
            barrier = Fraction(2*best(y, i-1)[0], H) if i else Fraction()
            prediction += Fraction(H**s, 2**(i*(s+1))) * (1-barrier**(s+1))
    profile = sum(Fraction(best(y, n)[0], 2**n)**(s+1) for y in range(3**n))
    assert prediction == profile / 3**n
    return prediction / (s+1)


def first_visits(N, n):
    rows = list(range(N))
    visits = {}
    sums = []
    for t in range(n+1):
        total = 0
        for x, y in enumerate(rows):
            if y not in visits:
                visits[y] = (t, x)
                total += y*y
        sums.append(total)
        rows = [step(y) for y in rows]
    return visits, sums


def check_copies():
    count = 0
    for M in range(1, 13):
        for n in range(5, 13):
            visits, _ = first_visits(M*2**n, n)
            for j in range(M):
                x = 27+j*2**n
                first = visits[walk(x, n)[0]] == (n, x)
                if n < 8:
                    if j == M-1:
                        assert first == (M >= (2, 6, 8)[n-5])
                    else:
                        continue
                else:
                    v = 31+9*j*2**(n-3)
                    assert walk(v, n-3)[0] == walk(x, n)[0]
                    assert first == (v >= M*2**n) == (9*j >= 8*M)
                count += 1
    print(f"{count} copy comparisons with direct first visits")
    hits = [(x, t, h) for x in range(34) for t in range(59)
            for y, h in [walk(x, t)] if y == 46]
    assert hits == [(27, 58, 37), (31, 55, 35)]
    print("All visits to 46 from 0 through 33 by time 58", hits)


if __name__ == "__main__":
    for N, expected in [(16, [1240, 1218, 1901, 2809, 6400]),
                        (40, [20540, 17752, 23206, 31005, 30410])]:
        _, sums = first_visits(N, 4)
        assert sums == expected
        print(N, "starts", sums, "total", sum(sums))
    for s in range(1, 4):
        A = [compare(n, s) for n in range(8)]
        print(f"s={s}, identity through n=7, first four totals", *A[:4])
    check_copies()
