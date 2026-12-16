"""Reverse binary powers. Pure Python 3, no files or external packages.

Compare the formula with reachable products of the elementary machines.
The product never uses the symbolic residuals. Minimize it by refining
partitions of the labeled transition graph, including final outputs.
A separate check compares the two machines with integer iteration.
"""
from collections import Counter, deque


def step(n, ordinary):
    if n % 2 == 0:
        return n // 2
    return 3 * n + 1 if ordinary else (3 * n + 1) // 2


def walk(k, x, ordinary):
    for _ in range(k):
        x = step(x, ordinary)
    return x


def bits(n):
    return bin(n)[2:][::-1] if n else ""


def transition(state, bit, ordinary):
    """Closed form. State (r,h,c) represents H^r(3^h u+c)."""
    r, h, c = state
    z = c + 3**h * int(bit)
    if r == 0:
        return (0, h, z // 2), str(z % 2)
    if z % 2 == 0:
        return (r - 1, h, z // 2), ""
    short = int(ordinary and r == 1)
    return (max(0, r - 1 - ordinary), h + 1, (3 * z + 1) // 2), "0" * short


def end(state, ordinary):
    r, _, c = state
    return bits(walk(r, c, ordinary))


def rows(max_k):
    # Distinct (rise count, height) pairs grouped by rise count.
    pairs = {(0, 0)}
    for _ in range(max_k):
        yield Counter(h for h, c in pairs)
        pairs = {(h + z % 2, step(z, False)) for h, c in pairs
                 for z in (c, c + 3**h)}


def count(k, ordinary, sizes):
    tree = sum(n for d, row in enumerate(sizes)
               for h, n in row.items() if d + ordinary * h < k)
    height = (k + ordinary) // (1 + ordinary)
    return tree, (3**(height + 1) - 1) // 2


# Independent elementary machines. -2 = start, -1 = copy, 0..2 = carry.
# Edge labels are written least bit first. Positive inputs end in 1.
def elementary(q, a, ordinary):
    return {
        -2: ((-1, ""), (2, "0" if ordinary else "")),
        -1: ((-1, "0"), (-1, "1")),
        0: ((0, "0"), (1, "1")),
        1: ((0, "1"), (2, "0")),
        2: ((1, "0"), (2, "1")),
    }[q][int(a)]


def pipeline(p, a, ordinary, finish=False):
    states = []
    for q in p:
        out = ""
        for bit in a:
            q, emitted = elementary(q, bit, ordinary)
            out += emitted
        states.append(q)
        if finish and q > 0:
            out += bits(q)
        a = out
    return tuple(states), a


def minimize(k, ordinary):
    # Enumerate the raw product lazily, then compare with the arithmetic
    # description on every reachable edge and final output.
    start = (-2,) * k
    todo = deque([(start, (k, 0, 0))])
    pairs = set()
    edges = {}
    finals = {}
    while todo:
        p, state = todo.popleft()
        if (p, state) in pairs:
            continue
        pairs.add((p, state))
        finals[p] = pipeline(p, "", ordinary, True)[1]
        assert finals[p] == end(state, ordinary)
        edges[p] = []
        for a in "01":
            target, output = pipeline(p, a, ordinary)
            nxt, check = transition(state, a, ordinary)
            assert output == check
            edges[p].append((output, target))
            todo.append((target, nxt))
    classes = {p: 0 for p in edges}
    while True:
        by_key = {}
        refined = {}
        for p, row in edges.items():
            key = (classes[p], finals[p], *((out, classes[t]) for out, t in row))
            refined[p] = by_key.setdefault(key, len(by_key))
        if classes == refined:
            break
        classes = refined
    assert len({s for p, s in pairs}) == len(by_key)
    return len(edges), len(by_key)


def direct_check(k, ordinary, width=10):
    for x in range(1, 2**width):
        state = (k, 0, 0)
        word = ""
        for bit in bits(x):
            state, out = transition(state, bit, ordinary)
            word += out
        assert word + end(state, ordinary) == bits(walk(k, x, ordinary))


if __name__ == "__main__":
    sizes = list(rows(16))
    print("clock     k  initial    carry    total  product  refined")
    for ordinary in (False, True):
        for k in range(17):
            tree, tail = count(k, ordinary, sizes)
            label = "ordinary" if ordinary else "shortcut"
            direct_check(k, ordinary)
            line = f"{label} {k:2} {tree:8} {tail:8} {tree + tail:8}"
            if k <= (12 if ordinary else 8):
                raw, reduced = minimize(k, ordinary)
                assert tree + tail == reduced
                line += f" {raw:8} {reduced:8}"
            print(line)
