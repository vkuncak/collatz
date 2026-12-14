"""Exact examples of the two height tests, recording each value once."""
from central import step, forward


def inspect(n):
    N, end, cut = 256**n, 8*n, 432**n
    column = list(range(N))
    seen = set()
    kept = first = split = both = 0
    scale = N**4
    for j in range(end+1):
        new = set(column) - seen
        seen.update(new)
        early = j <= end//2
        below = {y for y in new if y < cut}
        chosen = {y for y in new if 16**j * y**4 < 27**j * scale}
        # At the halfway column the two comparisons are identical.
        if j == end//2:
            assert chosen == below
            print(f"step {j}, new values {len(new)}, sum {sum(new)}, below {sum(below)}")
        if early:
            assert chosen <= below
            first += sum(new)
            both += sum(below)
        else:
            assert below <= chosen
        kept += sum(chosen)
        split += sum(below)
        if j != end:
            column = [step(x) for x in column]
    assert seen == forward(N, end)
    assert split == sum(y for y in seen if y < cut)
    print(f"through step {end}, {N} starts, cut {cut}, total {sum(seen)}")
    print(f"by halfway {first}, below {split}, both {both}, moving cut {kept}")


if __name__ == "__main__":
    for n in (1, 2):
        inspect(n)
