"""Independent forward check of three periods at short deadlines."""


def table(n):
    period = 3**n
    top = 3*period
    start = list(range(top))
    best = list(range(top))
    score = [2**n]*top
    # A maximizing multiplier is at least one, hence its source is at most y.
    # The same bound for the least source follows from the empty path.
    for x in range(top):
        y = x
        p = 2**n
        for i in range(n):
            odd = y % 2
            y = (3*y+1)//2 if odd else y//2
            p = p//2 * (3 if odd else 1)
            if y >= top:
                continue
            start[y] = min(start[y], x)
            if p > score[y] or (p == score[y] and x < best[y]):
                score[y], best[y] = p, x
    err = [(2**n*y)//score[y]-start[y] for y in range(top)]
    moved = 0
    for y in range(2*period):
        stride, rem = divmod(6**n, score[y])
        assert rem == 0
        assert score[y+period] == score[y]
        assert start[y+period] == best[y]+stride == best[y+period]
        assert err[y]-err[y+period] == best[y]-start[y] >= 0
        moved += int(start[y] < best[y])
    assert max(err) == max(err[:period])
    print(n, top, max(err), err.index(max(err)), moved)


if __name__ == "__main__":
    print("deadline, targets, largest error, first witness, strict decreases")
    for n in range(11):
        table(n)
