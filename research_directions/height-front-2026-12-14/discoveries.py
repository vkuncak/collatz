"""Exact examples of the two height tests, recording each value once."""
from central import step, forward


def inspect(n):
    N, end, cut = 256**n, 8*n, 432**n
    column = list(range(N))
    seen = set()
    kept = first = split = both = 0
    groups = [0]*4
    optimal_error = 0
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
        accepted = sum(chosen)
        optimal_error += min(accepted, sum(new)-accepted)
        for y in new:
            groups[2*(y not in below) + (y not in chosen)] += y
        kept += accepted
        split += sum(below)
        if j != end:
            column = [step(x) for x in column]
    assert seen == forward(N, end)
    assert split == sum(y for y in seen if y < cut)
    print(f"through step {end}, {N} starts, cut {cut}, total {sum(seen)}")
    high = {y for y in seen if y >= cut}
    high_early = {y for y in forward(N, end//2) if y >= cut}
    high_late = high - high_early
    assert sum(high_early) == first - both
    assert sum(high_late) == sum(seen) - split - sum(high_early)
    for when, group in (("early", high_early), ("late", high_late)):
        print(when, "high count", len(group), "at least twice", sum(y >= 2*cut for y in group),
              "sum", sum(group))
    assert sum(groups) == sum(seen)
    assert groups[0] + groups[1] == split
    assert groups[0] + groups[2] == kept
    print(f"by halfway {first}, below {split}, both {both}, moving cut {kept}")
    print("both, fixed only, moving only, neither", *groups)
    print("time cut error", first+split-2*both, "best moving prediction error", optimal_error)


if __name__ == "__main__":
    for n in (1, 2):
        inspect(n)
