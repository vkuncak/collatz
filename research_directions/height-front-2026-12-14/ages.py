"""Two exact ways to count the unused steps of distinct high values."""
from fractions import Fraction

from central import step


def inspect(N, t, cut):
    # One row at a time. Later rows may improve the recorded date.
    first = {}
    for x in range(N):
        y = x
        for j in range(t + 1):
            if y >= cut:
                first[y] = min(first.get(y, t), j)
            y = step(y)
    steps = sum(t - j for j in first.values())

    # Independently retain one copy per distinct value in each column.
    # Count the entries already known at each strictly earlier deadline.
    column = set(range(N))
    seen = set()
    total = 0
    for i in range(t + 1):
        seen.update(y for y in column if y >= cut)
        if i < t:
            total += len(seen)
            column = {step(y) for y in column}
    assert first.keys() == seen
    assert steps == total
    amount = sum(seen)
    if N == 2**t and cut == 3**(t-1):
        assert sorted(first.values()) == [t-2, t-1, t]
        assert steps == 3
        assert amount == 19 * 3**(t-2) - 3
    return len(seen), steps, amount


def report(name, N, t, cut):
    count, time, amount = inspect(N, t, cut)
    print(name, N, t, cut, count, time, amount, Fraction(amount, cut * time))


if __name__ == "__main__":
    print("test N t X count time sum sum/(X*time)")
    report("small", 16, 4, 21)
    for n in range(1, 5):
        t = 4*n
        report("center", 2**t, t, 27**n)
        report("top", 2**t, t, 3**(t-1))
    for n in range(1, 3):
        report("early", 256**n, 4*n, 432**n)
        report("full", 256**n, 8*n, 432**n)
