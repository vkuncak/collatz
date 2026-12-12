"""First positive F-return to a residue set, or to 0. Run with --help."""
from argparse import ArgumentParser
from pathlib import Path
import sys

from sparse import SIX, sparse, survives

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "landing-dynamics-2026-12-12"))
from index_map import step


def jump(k, target=sparse):
    """Return the original index, F time, and shortcut time to that index.

    Supply a target with a hitting proof. With the provided predicates the
    search terminates unconditionally, including for a hypothetical cycle.
    """
    if k == 0:
        return 0, 1, 0  # absorbed at index 0, no further T simulation needed
    i = t = 0
    while True:
        v, w = step(k)
        i += 1
        t += len(w)
        if v is None or v == 0 or target(v):
            return v or 0, i, t
        k = v


def expand(n):
    if n == 0:
        return 0
    q, r = divmod(n-1, 6)
    return 27*q+SIX[r]


def label(k):
    if k == 0:
        return 0
    q, r = divmod(k, 27)
    return 1+6*q+SIX.index(r)


def packed(n):
    return label(jump(expand(n), lambda k: k % 27 in SIX)[0])


def check():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert [packed(i) for i in range(12)] == [0,2,5,7,1,3,0,9,1,0,8,0]
    for i in range(10000):
        assert label(expand(i)) == i
    for target in (sparse, lambda k: survives(k, 3), lambda k: survives(k, 8)):
        for k in range(1, 5001):
            j, ftime, ttime = jump(k, target)
            # Independently scan the original shortcut trajectory.
            x, count = 27*k+20, 0
            for t in range(1, ttime+1):
                x = (3*x+1)//2 if x % 2 else x//2
                if x == 1 or x % 27 == 20:
                    count += 1
                    if x // 27 == 0 or target(x//27):
                        break
            assert (t, count, x//27) == (ttime, ftime, j)
            assert j == 0 or target(j)
    print("First 12 packed outputs match Lean, 10000 labels and 15000 first returns verified.")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("k", type=int, nargs="?", help="initial index k, or label with --packed")
    p.add_argument("--steps", type=int, default=10)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--depth", type=int, help="fixed ternary depth >=3 (default adaptive)")
    mode.add_argument("--packed", action="store_true", help="use consecutive six-class labels")
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.check:
        check()
    if args.depth is not None and args.depth < 3:
        p.error("--depth must be at least 3")
    if args.k is not None:
        if args.k < 0 or args.steps < 0:
            p.error("Use nonnegative inputs")
        k = args.k
        for _ in range(args.steps):
            if not k:
                break
            if args.packed:
                n = packed(k)
                print(f"label {k} -> {n}    index {expand(k)} -> {expand(n)}")
                k = n
            else:
                v, i, t = jump(k, sparse if args.depth is None else lambda a: survives(a, args.depth))
                print(f"index {k} -> {v}    F steps {i}, shortcut steps {t}")
                k = v
    elif not args.check:
        p.print_help()
