"""Exact membership and first positive return for the set J in RECURRENT.md.

Examples:
    python3 -B recurrent.py --check
    python3 -B recurrent.py --index 117
    python3 -B recurrent.py --index 69 --steps 2
    python3 -B recurrent.py --seed 927

Membership enumerates seeds. A logarithmic bound on shortcut time does
not bound the cost of deciding membership.
"""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "index-restrictions-2026-12-12"))
from jump import jump
from sparse import sparse

K = 10**11


def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def seed_output(x):
    """Return the kept index for seed x, or None on a failed test or hit of 1."""
    if x < 2:
        raise ValueError("Seed must be at least 2")
    s = ((x-1).bit_length()+1)//2  # 4**(s-1) < x <= 4**s
    b = s//K
    y = x
    for _ in range(3*s):
        y = shortcut(y)
        if y == 1 or (y << b) < x:
            return None
    # Require a strictly later adaptive visit. Only its endpoint is guarded.
    while True:
        y = shortcut(y)
        if y == 1:
            return None
        if y % 27 == 20 and sparse(y//27):
            return y//27 if (y << b) >= x else None


def seed_limit(z):
    """Largest seed compatible with the final guard for output height z."""
    if z < 2:
        raise ValueError("Output height must be at least 2")
    s = 1
    # Further shells are impossible once 4**(s-1) / 2**(s//K) reaches z.
    while 4**(s-1) < (z << (s//K)):
        limit = min(4**s, z << (s//K))
        s += 1
    return limit


class Target:
    """Remember the least witnessing seed for each index seen so far."""

    def __init__(self):
        self.through = 1
        self.seeds = {}

    def extend(self, limit):
        for x in range(self.through+1, limit+1):
            k = seed_output(x)
            if k is not None:
                self.seeds.setdefault(k, x)
        self.through = max(limit, self.through)

    def witness(self, k):
        if not sparse(k):
            return None
        if k not in self.seeds:
            self.extend(seed_limit(27*k+20))
        return self.seeds.get(k)

    def __call__(self, k):
        return self.witness(k) is not None


recurrent = Target()


def first_return(k):
    """Return (index, F steps, shortcut steps) to J or absorbing index 0."""
    if k < 0:
        raise ValueError("Index must be nonnegative")
    return jump(k, recurrent)


def check():
    if not __debug__:
        raise RuntimeError("Run checks with assertions enabled")
    # The first guard ends at 3s. A later dip to 167 is permitted for 207.
    assert seed_output(207) == 15
    assert seed_output(327) is None  # endpoint 182 fails the last guard
    assert seed_output(991) == 188  # skip 5366 at time 3s, take 5096 later

    recurrent.extend(seed_limit(27*200+20))
    members = [k for k in range(201) if recurrent(k)]
    assert members == [6, 9, 15, 24, 26, 33, 36, 42, 60, 69, 105, 123, 188]
    assert recurrent.witness(69) == 927 and recurrent.witness(188) == 495
    assert all(sparse(k) and not recurrent(k) for k in (117, 198))
    print("J through index 200:", *members)
    print("Least seeds for indices 69 and 188 are 927 and 495.")

    # Independently scan the shortcut orbit, counting every F visit.
    assert first_return(0) == (0, 1, 0)
    for start in (4, 6, 26, 69):
        index, ftime, ttime = first_return(start)
        y, visits = 27*start+20, []
        for t in range(1, ttime+1):
            y = shortcut(y)
            if y == 1 or y % 27 == 20:
                visits.append(y//27)
                if y//27 == 0 or recurrent(y//27):
                    break
        assert (visits[-1], len(visits), t) == (index, ftime, ttime)
        if start == 69:
            assert visits == [117, 198, 167, 188] and ttime == 16
            print("F path from 69:", *visits, "(first J return in 16 shortcut steps)")
    print("Verified the guards, membership examples and first positive returns.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--seed", type=int, help="run the rule for one seed >= 2")
    parser.add_argument("--index", type=int, help="test a nonnegative index k")
    parser.add_argument("--steps", type=int, default=0, help="number of J returns from k")
    args = parser.parse_args()
    if args.steps < 0 or (args.steps and args.index is None):
        parser.error("--steps needs --index and a nonnegative count")
    if args.seed is not None and args.seed < 2:
        parser.error("seed must be at least 2")
    if args.index is not None and args.index < 0:
        parser.error("index must be nonnegative")
    if args.check:
        check()
    if args.seed is not None:
        print(f"seed {args.seed}, kept index {seed_output(args.seed)}")
    if args.index is not None:
        k = args.index
        x = recurrent.witness(k)
        print(f"index {k}, in A {sparse(k)}, in J {x is not None}, least seed {x}")
        for _ in range(args.steps):
            if k == 0:
                break
            j, i, t = first_return(k)
            print(f"index {k} -> {j}    F steps {i}, shortcut steps {t}")
            k = j
    elif not args.check and args.seed is None:
        parser.print_help()


if __name__ == "__main__":
    main()
