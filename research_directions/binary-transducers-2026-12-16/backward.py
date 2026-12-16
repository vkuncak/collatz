"""Padded binary ancestors of 1 under the exact shortcut T.

No binary width. Read the low bit first. A node describes a finite SET OF
VALUES with every possible zero padding, never a count of padded strings.
State 0 rejects all continuations, state 1 accepts just the all-zero ones.
"""

import argparse


class Table:
    def __init__(self):
        self.edges = [(0, 0), (1, 0)]
        self.index = {(0, 0): 0, (1, 0): 1}
        self.size = [0, 1]
        self.first_gap = [0, 1]
        self.largest = [-1, 0]
        self.memo = {}

    def pair(self, even, odd):
        key = (even, odd)
        if key not in self.index:
            self.index[key] = len(self.edges)
            self.edges.append(key)
            self.size.append(self.size[even] + self.size[odd])
            self.first_gap.append(min(2*self.first_gap[even], 2*self.first_gap[odd] + 1))
            self.largest.append(max(2*self.largest[even], 2*self.largest[odd] + 1))
        return self.index[key]

    def pull(self, state, c):
        """Return the node for {q : 3*q + c belongs to state}."""
        if state < 2:
            return state if c == 0 else 0
        key = 3*state + c
        if key not in self.memo:
            left = self.pull(self.edges[state][c % 2], c // 2)
            right = self.pull(self.edges[state][(3+c) % 2], (3+c) // 2)
            self.memo[key] = self.pair(left, right)
        return self.memo[key]

    def previous(self, state):
        return self.pair(state, self.pull(state, 2))

    def roots(self, steps, cumulative):
        root = self.pair(0, 1)  # {1}
        yield root
        for n in range(1, steps+1):
            root = self.pair(root, 1) if cumulative and n == 1 else self.previous(root)
            assert self.largest[root] == 1 << n
            yield root

    def accepts(self, root, x, padding=0):
        """Follow the actual binary transitions, including high-end padding."""
        assert x >= 0 and padding >= 0
        while x:
            root = self.edges[root][x % 2]
            x //= 2
        for _ in range(padding):
            root = self.edges[root][0]
        while root > 1:
            root = self.edges[root][0]
        return bool(root)

    def least_missing(self, root):
        """Least POSITIVE missing value. The first_gap table also considers 0."""
        result = 1
        scale = 1
        while root > 1:
            root, odd = self.edges[root]
            candidate = scale * (2*self.first_gap[odd]+1)
            if scale == 1 or candidate < result:
                result = candidate
            scale *= 2
        return min(scale, result)

    def reachable(self, root):
        todo, seen = [root], set()
        while todo:
            s = todo.pop()
            if s not in seen:
                seen.add(s)
                todo.extend(self.edges[s])
        return seen

    def layers(self, root):
        """Distinct residuals at each low-bit depth, counting both terminals."""
        depth, layer = 0, {root}
        while True:
            yield depth, len(layer)
            if max(layer) < 2:
                return
            depth += 1
            layer = {t for s in layer for t in self.edges[s]}


def predecessors(S):
    return {2*y for y in S} | {(2*y-1)//3 for y in S if y % 3 == 2}


def brute_sets(S):
    """Independent residual computation on explicit integers."""
    todo, seen = [frozenset(S)], set()
    while todo:
        R = todo.pop()
        if R not in seen:
            seen.add(R)
            for b in (0, 1):
                todo.append(frozenset(x//2 for x in R if x % 2 == b))
    return seen


def validate(table, root, S):
    assert table.size[root] == len(S)
    assert all(table.accepts(root, x, x % 5) for x in S)
    assert not table.accepts(root, 0, 4)
    assert len(table.reachable(root)) == len(table.edges)
    expected = brute_sets(S)
    assert len(expected) == len(table.edges)
    decoded = [frozenset(), frozenset({0})]
    for even, odd in table.edges[2:]:
        decoded.append(frozenset({2*x for x in decoded[even]} | {2*x+1 for x in decoded[odd]}))
    assert set(decoded) == expected and decoded[root] == S
    assert table.least_missing(root) == next(x for x in range(1, len(S)+2) if x not in S)


def independent_count(n, tail=12):
    """Count exact-time starts by splitting the inverse tree.

    The number of t-step ancestors of y depends only on y mod 3**t.
    Build this small periodic table, then stop a direct tree search t
    steps early. No binary languages or state minimization are used.
    """
    tail = min(n, tail)
    lookup = [1]
    for _ in range(tail):
        m = len(lookup)
        lookup = [lookup[(2*y) % m] + (lookup[(2*y-1)//3 % m] if y % 3 == 2 else 0)
                  for y in range(3*m)]
    # Multiples of three have one ancestor at every depth.
    pending, result = [(1,n-tail)], 0
    while pending:
        y,t = pending.pop()
        if t == 0:
            result += lookup[y % len(lookup)]
        elif y % 3 == 0:
            result += 1
        else:
            pending.append((2*y,t-1))
            if y % 3 == 2:
                pending.append(((2*y-1)//3,t-1))
    return result


def compute(n, cumulative, check, layers):
    table = Table()
    S = {1}
    sizes = []
    label = 'within' if cumulative else 'exact'
    for t, root in enumerate(table.roots(n, cumulative)):
        if check and t <= 32:
            if t:
                S = predecessors(S) | ({1} if cumulative else set())
            validate(table, root, S)
        sizes.append(table.size[root])
        print(label, t, sizes[-1], len(table.edges), (len(table.edges)-1).bit_length(),
              table.least_missing(root), sep=',')
    if layers:
        peak = max(table.layers(root), key=lambda p: p[1])
        print(f'# {label} peak layer at n={n} is depth {peak[0]}, {peak[1]} residuals')
    return sizes


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?', default=32, help='maximum number of steps')
    parser.add_argument('--check', action='store_true', help='check explicit levels through 32 and independent value counts up to 64')
    parser.add_argument('--layers', action='store_true', help='compute widest layer at final deadline')
    args = parser.parse_args()
    if args.n < 0:
        parser.error('n must be nonnegative')
    print('mode,n,values,states,bits,least_missing_positive')
    E = compute(args.n, False, args.check, args.layers)
    B = compute(args.n, True, args.check, args.layers)
    assert B == [E[0]] + [a+b for a,b in zip(E, E[1:])]
    if args.check:
        t = min(64, args.n)
        for k in {t, max(t-1,0)}:
            assert E[k] == independent_count(k)
