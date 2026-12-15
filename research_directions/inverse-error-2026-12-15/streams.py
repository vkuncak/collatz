"""Report Collatz candidates by streaming sorted sums of pairs of word pieces.

Python 3.10+. An executable reference for the complexity argument, intended for
small examples. Large-integer arithmetic is exact. This script supplies no Lean
premise. Run without arguments for exhaustive comparisons at small sizes.
"""
import argparse
from bisect import bisect_left
from collections import defaultdict, deque
from heapq import heapify, heappop, heappush
from time import perf_counter


def step(x):
    return x // 2 if not x & 1 else (3*x+1) // 2


def replay(x, t):
    y = x
    for i in range(t):
        y = step(y)
        if y < x:
            return i+1, y
    return None, y


def cutoff(t):
    """Correction for the strict rule. See DropScan.correctionLimit."""
    return max(((i-h)*2**i // (2*(2**i-3**h))
                for i in range(1, t+1) for h in range(i+1) if 3**h < 2**i),
               default=0)


def pairs(A, B, modulus):
    """Stream (residue, constant) sums. Inputs sorted by residue."""
    if len(A) > len(B):
        A, B = B, A
    if not A:
        return
    # Each row is sorted after rotation at the modular wrap.
    m = len(B)
    heap = []
    for i, (a, _) in enumerate(A):
        j = bisect_left(B, (modulus-a,)) % m
        heap.append(((a+B[j][0]) % modulus, i, j, m))
    heapify(heap)
    while heap:
        r, i, j, left = heappop(heap)
        yield r, A[i][1]+B[j][1]
        if left > 1:
            j = (j+1) % m
            heappush(heap, ((A[i][0]+B[j][0]) % modulus, i, j, left-1))


class Sweep:
    def __init__(self, k, t, rule="strict", outer=0):
        assert t >= max(k, 2) and 0 <= outer <= t and rule in ("strict", "paid")
        self.t, self.k, self.rule = t, k, rule
        self.N, self.M = 2**k, 2**t
        self.r = outer
        self.q = (11*t+36-8*outer) // 32
        self.inv = [pow(3, -i, self.M) for i in range(t+1)]
        self.groups = self.peak_list = self.peak_queue = self.work = 0

    def accepts(self, i, h):
        if self.rule == "strict":
            return 2**i < 3**h
        return (2*(self.t+1)-(i-h))*2**i <= 2*(self.t+1)*3**h

    def piece(self, start, weight, budget):
        # c is the local C before multiplication by external powers.
        def rec(i, h, c, left):
            if left <= 0 or i == self.t:
                yield (i, h), ((-c * self.inv[h] << start) % self.M, c)
                return
            if self.accepts(i+1, h+1):
                yield from rec(i+1, h+1, 3*c+(1 << (i-start)), left-1)
            if self.accepts(i+1, h):
                yield from rec(i+1, h, c, left-2)
        yield from rec(start, weight, 0, budget)

    def batches(self, start, weight):
        groups = defaultdict(list)
        for key, item in self.piece(start, weight, self.q):
            groups[key].append(item)
        self.peak_list = max(self.peak_list, sum(map(len, groups.values())))
        return groups.items()

    def blocks(self):
        # Do not store the outer list. It can be larger than all four inner lists.
        for (i, h), (ax, cx) in self.piece(0, 0, self.r):
            for (j, u), A in self.batches(i, h):
                for (a, v), B in self.batches(j, u):
                    for (b, w), C in self.batches(a, v):
                        for (t, z), D in self.batches(b, w):
                            if t != self.t:
                                continue
                            assert 2*a >= t
                            self.groups += 1
                            self.work += len(A)*len(B)+len(C)*len(D)
                            # The left stream gives MINUS the prefix address,
                            # the right PLUS the suffix address. Also carry the
                            # four contributions to the ordinary affine constant.
                            L1 = sorted(((-r-ax) % self.M, (c << i)*3**(z-u)+cx*3**(z-h))
                                        for r, c in A)
                            L2 = sorted(((-r) % self.M, (c << j)*3**(z-v)) for r, c in B)
                            R1 = sorted((r, (c << a)*3**(z-w)) for r, c in C)
                            R2 = sorted((r, c << b) for r, c in D)
                            yield a, z, L1, L2, R1, R2

    def doubled(self, C, D):
        for offset in (0, self.M):
            for z, c in pairs(C, D, self.M):
                yield z+offset, c

    def count(self):
        # The two ranks move independently. Never build a queue of matches.
        total = 0
        for _, _, A, B, C, D in self.blocks():
            lo, hi = self.doubled(C, D), self.doubled(C, D)
            a, b = next(lo)[0], next(hi)[0]
            active = 0
            for q, _ in pairs(A, B, self.M):
                while a < q:
                    active -= 1
                    a = next(lo, (2*self.M,))[0]
                while b < q+self.N:
                    active += 1
                    b = next(hi, (2*self.M,))[0]
                total += active
        return total

    def report(self):
        for a, z, A, B, C, D in self.blocks():
            row = self.doubled(C, D)
            s, c = next(row)
            queue = deque()
            power = 3**z
            for q, e in pairs(A, B, self.M):
                while queue and queue[0][0] < q:
                    queue.popleft()
                while s < q+self.N:
                    if s >= q:
                        queue.append((s, c))
                    s, c = next(row, (2*self.M, 0))
                self.peak_queue = max(self.peak_queue, len(queue))
                assert len(queue) <= 2**max(0, self.k-a)
                for r, f in queue:
                    x = r-q
                    y, remainder = divmod(power*x+e+f, self.M)
                    assert not remainder and 0 <= x < self.N
                    yield x, y

    def exact(self):
        """Produce precisely the starts waiting at t and their iterates."""
        if self.rule == "strict":
            yield from self.report()
            # DropScan.exact_small covers t<=447. Larger times can use
            # the finite correction without any outside analytic input.
            if self.t <= 447:
                return
            for x in range(2, min(self.N, cutoff(self.t))):
                j, y = replay(x, self.t)
                if j is None:
                    v = x
                    h = 0
                    for i in range(1, self.t+1):
                        h += v & 1
                        v = step(v)
                        if not self.accepts(i, h):
                            yield x, y
                            break
        else:
            for x in range(2, min(self.t, self.N)):
                j, y = replay(x, self.t)
                if j is None:
                    yield x, y
            for x, y in self.report():
                if x >= self.t and replay(x, self.t)[0] is None:
                    yield x, y


def trials():
    assert cutoff(65) == cutoff(122) == 1052
    for k in range(2, 12):
        for t in {k, k+1, 3*k//2, 191*k//100}:
            expected = {}
            for x in range(2, 1 << k):
                j, y = replay(x, t)
                if j is None:
                    expected[x] = y
            for r in (0, 3*k//5):
                for rule in ("paid", "strict"):
                    s = Sweep(k, t, rule, r)
                    assert s.count() == sum(1 for _ in s.report())
                    assert sorted(s.exact()) == sorted(expected.items())
                    if rule == "strict":
                        assert s.count() == len(expected)
    print("Every small count, emitted set and end state agrees with direct iteration.")


def run(k, t, r, rule, budget):
    s = Sweep(k, t, rule, r)
    start = perf_counter()
    count = s.count()
    elapsed = perf_counter()-start
    print(f"k={k} t={t} outer={r} quota={s.q} rule={rule} candidates={count} "
          f"groups={s.groups} pairs={s.work} largest_pool={s.peak_list} count_s={elapsed:.4f}",
          flush=True)
    s = Sweep(k, t, rule, r)
    start = perf_counter()
    n = misses = late = digest = 0
    for x, y in s.exact():
        n += 1
        digest += x
        # Look for an actual drop below x, even when y is much larger.
        for i in range(1, budget+1):
            y = step(y)
            if y < x:
                late = max(late, t+i)
                break
        else:
            misses += 1
    if rule == "strict" and t <= 447:
        assert count == n
    print(f"waiting={n} sum={digest} max_queue={s.peak_queue} latest_resolved_after_cut={late} "
          f"deadline={t+budget} unresolved={misses} report_and_finish_s={perf_counter()-start:.4f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("k", type=int, nargs="?")
    parser.add_argument("--rate", type=int, default=191, choices=(150,191))
    parser.add_argument("--outer", action="store_true")
    parser.add_argument("--paid", action="store_true")
    parser.add_argument("--extra", type=int, default=512)
    args = parser.parse_args()
    if args.k is None:
        trials()
    else:
        assert args.k >= 2 and args.extra >= 0
        run(args.k, args.rate*args.k//100, (3*args.k//5 if args.outer else 0),
            "paid" if args.paid else "strict", args.extra)
