"""Direct shortcut iteration for the odd-start projection of a single column."""


def columns(j, t):
    odd = set()
    layers = [set() for _ in range(t+1)]
    paths = []
    for x in range(j << t, (j+1) << t):
        y, d = x, 0
        for _ in range(t):
            if y % 2:
                y = (3*y+1)//2
            else:
                y //= 2
                d += 1
        paths.append((x, d, y))
        layers[d].add(y)
        if x % 2:
            odd.add((d, y))
    for x, d, y in paths:
        if d >= 5 and t-d >= 2:
            assert (d, y) in odd, (j, t, x)
    return layers, {y for _, y in odd}


def loss(j, t, d):
    power = 3**(t-d)
    return j*power+(power-1)//(1 if d % 2 else 2)


def main():
    print("t | number of heights | from odd starts | missing in block 1")
    checks = 0
    for t in range(1, 17):
        for j in (0, 1, 2, 3, 17, 10**30):
            layers, odd = columns(j, t)
            checks += 1
            values = set().union(*layers)
            if j == 0:
                continue  # equal heights from different layers can coincide here
            assert sum(map(len, layers)) == len(values)
            for d, layer in enumerate(layers):
                expected = {loss(j, t, d)} if 0 < d and (d <= 4 or t-d <= 1) else set()
                assert layer-odd == expected, (j, t, d)
            assert len(values-odd) == min(t, 6)
            if j == 1:
                for d in range(t-1):
                    top = {y for y in values if y >= 3**(t-d)}
                    assert len(top-odd) == min(d, 4)
                print(t, len(values), len(odd), sorted(values-odd), sep=" | ")
    print("Checked", checks, "blocks, including block zero for the replacement rule.")


if __name__ == "__main__":
    main()
