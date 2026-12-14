"""Exact search for records in a dyadic band, using positive prefixes.

Only the Python standard library is required. No convergence or delay
input is used. The search remains exponential at long deadlines.
"""
import argparse

from peaks import prefix_starts, shortcut, tick


def triangle(d):
    """A row of Pascal's triangle with forbidden prefixes removed."""
    row = [1]
    for i in range(1, d+1):
        row = [x+y for x, y in zip(row+[0], [0]+row)]
        if 3**(len(row)-1) << i >= 3**i:
            row.pop()
    return row


def count(d, r):
    return sum(n for e, n in enumerate(triangle(d)) if 3**e << r < 3**r)


def candidates(k, r):
    """Yield a start and its value at d=k-1, avoiding the initial d steps.

    At depth i, x holds the low i bits. The i-th state for the
    representative x is y. Lifting to x+2**i adds m=3**h to y.
    Keep both children if legal. The final high bit is always one.
    """
    if k < 1 or r < 0:
        raise ValueError("Expected k >= 1 and r >= 0")
    d = k-1
    # Every active d-bit prefix has already passed the time test if r >= d.
    if not r:
        return
    cap = sum(1 for e in range(1, min(d, r)+1) if 3**e << r < 3**r)
    stack = [(0, 0, 0, 1, 0)]
    while stack:
        i, x, y, m, falls = stack.pop()
        if i == d:
            yield x+(1 << i), y+m
            continue
        # Only the fall can fail either test.
        y_odd = y % 2
        odd_start = x if y_odd else x+(1 << i)
        odd_input = y if y_odd else y+m
        stack.append((i+1, odd_start, (3*odd_input+1)//2, 3*m, falls))
        if falls < cap and m > (2 << i):
            even_start = x+(1 << i) if y_odd else x
            even_input = y+m if y_odd else y
            stack.append((i+1, even_start, even_input//2, m, falls+1))


def search(k, r):
    """Find R(k,k+r), breaking ties by earliest time then least start."""
    best = (3**k-1, -k, 1-(1 << k))
    checked = 0
    for x, y in candidates(k, r):
        checked += 1
        # We know all columns through k. Only the last r can improve.
        y = shortcut(y)
        for t in range(k+1, k+r+1):
            y = shortcut(y)
            if y >= best[0]:
                best = max(best, (y, -t, -x))
    assert checked == count(k-1, r)
    return checked, best[0], -best[1], -best[2]


def independent(k, r):
    """Use inverse parity words and whole runs. Omit the prefix test."""
    cap = min(k-1, sum(3**e << r < 3**r for e in range(1, min(k, r+1))))
    value = (3**k-1, -k, 1-(1 << k))
    for x in prefix_starts(k, cap):
        y, t = x, 0
        while t < k+r:
            cost, z = tick(y)
            if t+cost > k+r:
                a = k+r-t
                value = max(value, (((y+1) >> a)*3**a-1, -k-r, -x))
                break
            value = max(value, (2*z, -(t+cost-1), -x))
            y, t = z, t+cost
    return value[0], -value[1], -value[2]


def crosscheck(k, r):
    """Check all rows from scratch, including the later discarded ones."""
    best = (0, 0, 0)
    possible = {}
    for x in range(1 << (k-1), 1 << k):
        y = x
        h = 0
        growing = True
        for t in range(k+r+1):
            if t <= k-1:
                growing &= y >= x
                if t == k-1 and growing and 3**(t-h) << r < 3**r:
                    possible[x] = y
            best = max(best, (y, -t, -x))
            h += y % 2
            y = shortcut(y)
    generated = list(candidates(k, r))
    assert len(generated) == len(possible) and dict(generated) == possible
    assert search(k, r) == (len(possible), best[0], -best[1], -best[2])


def check():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    for k in range(1, 13):
        for r in (*range(13), 23, 64):
            crosscheck(k, r)
    print("Checked all starts for 180 small band/deadline pairs.")
    print("k all_deadlines r=3 r=6 r=9 r=12")
    for k in (5, 10, 17, 32, 64, 71, 128, 256):
        print(k, *[count(k-1, r) for r in (k-1, 3, 6, 9, 12)])
    print("k r candidates R(k,k+r) first_time least_start")
    for k, budgets in ((5, (3, 12)), (17, (9, 10, 12, 36)),
                       (32, (9, 12)), (64, (3, 6, 9)), (71, (9,)), (128, (6,))):
        for r in budgets:
            result = search(k, r)
            if k < 17 or r <= 12:
                assert result[1:] == independent(k, r)
            else:
                crosscheck(k, r)
            print(k, r, *result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", nargs=2, type=int, metavar=("K", "R"))
    parser.add_argument("--count", nargs=2, type=int, metavar=("K", "R"))
    args = parser.parse_args()
    if args.search:
        print(*search(*args.search))
    elif args.count:
        k, r = args.count
        if k < 1 or r < 0:
            parser.error("Expected k >= 1 and r >= 0")
        print(count(k-1, r))
    else:
        check()
