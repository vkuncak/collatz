"""Independent checks of the cyclic word search. Supply the compiled executable."""
import os
import subprocess
import sys
from collections import Counter
from itertools import product


def step(x, w):
    return ((x if x % 2 == 0 else 3*x + 1) % (1 << w)) // 2


def normalized(values):
    j = values.index(min(values))
    return tuple(values[j:] + values[:j])


def graph(w):
    """Find all cycles by visiting the actual states, with no parity filter."""
    visited = {0, 1}
    loops = set()
    for start in range(2, 1 << (w-1)):
        x = start
        seen = {}
        while x not in visited and x not in seen:
            seen[x] = len(seen)
            x = step(x, w)
        if x in seen:
            loops.add(normalized(list(seen)[seen[x]:]))
        visited.update(seen)
    return loops


def program(w, start, end, cut=None):
    args = [sys.argv[1], str(w), str(start), str(end)]
    if cut is not None:
        args.append(str(cut))
    output = subprocess.check_output(args, text=True, env=dict(os.environ, OMP_NUM_THREADS="1"))
    loops, counts = set(), {}
    for s in output.splitlines()[1:]:
        if s.startswith("period "):
            _, n, _, bits, _, *path = s.split()
            path = list(map(int, path))
            assert int(bits) == w and len(set(path)) == int(n) == len(path)
            assert min(path) > 1
            assert [step(x, w) for x in path] == path[1:] + path[:1]
            loops.add(normalized(path))
        else:
            bits, n, _, _, _, tests, _ = map(int, s.split())
            assert bits == w
            counts[n] = tests
    assert set(counts) == set(range(start, end+1))
    return loops, counts


def replays(n, w, a):
    """Enumerate full words, without the join, interval splits or buckets.

    Lift the fixed point through a extra bits. Each of the first a
    operations loses one bit of precision. The low w bits at time i
    must be in the lower half for i=0,...,a, exactly the join test.
    """
    count = 0
    M = 1 << w
    for word in product((0, 1), repeat=n):
        h = sum(word)
        if not h or (w == 64 and 3**h <= 3*(1 << n)):
            continue
        c = j = 0
        for i, odd in enumerate(word):
            j += odd
            if n*j > h*(i+1):
                break
            if odd:
                c = 3*c + (1 << i)
        else:
            m = M << a
            x = c*pow(2**n-3**h, -1, m) % m
            if x % M >= M//2:
                continue
            for odd in word[:a]:
                assert x % 2 == odd
                x = (3*x+1 if odd else x) // 2
                if x % M >= M//2:
                    break
            else:
                count += 1
    return count


def main():
    summary = Counter()
    for w in range(2, 20):
        expected = graph(w)
        actual, _ = program(w, 2, 19)
        assert {x for x in expected if len(x) <= 19} == actual
        for p in {len(x) for x in expected if len(x) > 19}:
            found, _ = program(w, p, p)
            assert found == {x for x in expected if len(x) == p}
        summary["graph"] += 1
    for w in (5, 9, 11, 13, 26, 32, 51, 64):
        for a in (1, 3, 4, 7, 10):
            if a >= w:
                continue
            _, counts = program(w, a+1, 15, a)
            for n, observed in counts.items():
                predicted = replays(n, w, a)
                assert observed == predicted, (w, n, a, observed, predicted)
                summary["replay"] += 1
    for w in (26, 51):
        z = ((1 << (w-1))-1)//601
        expected = normalized([64*z-1, 96*z-1, 144*z-1, 216*z-1, 324*z-1,
                               486*z-1, 128*z-2])
        actual, _ = program(w, 7, 7)
        assert expected in actual
    print("Small graphs checked", summary["graph"])
    print("Independent word and split checks", summary["replay"])
    print("Recovered the predicted 7-cycles at 26 and 51 bits")


if __name__ == "__main__":
    main()
