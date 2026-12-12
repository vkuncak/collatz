"""Compute the Collatz first return using only a quotient and a small residue.

Examples
    python3 -B index_map.py 7
    python3 -B index_map.py 1 --steps 12
    python3 -B index_map.py --branches 6
    python3 -B index_map.py --check
"""
import argparse


def step(k):
    """Return (next index or None, parity word). The input is a natural number."""
    if k < 0:
        raise ValueError("negative index")
    r = 20
    bits = []
    while True:
        m, a = divmod(k, 2)
        u = 27*a + r
        b = u % 2
        bits.append(str(b))
        factor = 1 + 2*b
        carry, r = divmod((factor*u + b)//2, 27)
        k = factor*m + carry
        if r == 20:
            return k, "".join(bits)
        if (k, r) == (0, 1):
            return None, "".join(bits)


def F(k):
    """Natural self-map, identifying the terminal value with index zero."""
    return step(k)[0] or 0


def branches(depth):
    """Generate all returning branches of depth at most 'depth' by residue.

    Even a prefix currently represented by the integer 1 admits larger
    lifts. Continue the search until the residue returns to 20.
    """
    active = [(0, 20, "", 1)]
    for t in range(depth):
        new = []
        for a, y, word, scale in active:
            for digit in (0, 1):
                z = y + 27*scale*digit
                b = z % 2
                value = ((1+2*b)*z + b)//2
                entry = (a + (digit << t), value, word + str(b), scale*(1+2*b))
                if value % 27 == 20:
                    yield entry[0], entry[1]//27, entry[2], entry[3]
                else:
                    new.append(entry)
        active = new


def check():
    f = {r: v for v, residues in [
        (2, [1, 7, 10, 16, 19, 25]), (1, [2, 5, 11, 14, 20, 23]),
        (0, [4, 8, 13, 17, 22]), (-1, [26])] for r in residues}
    assert set(f) == {r for r in range(27) if r % 3}
    for r in f:
        for b in (0, 1):
            s = 14*((1+2*b)*r+b) % 27
            assert 2*b-1 <= f[r]-f[s]+2*(s == 20)+(r == s == 26)
    for k in range(100000):
        v, w = step(k)
        x = 27*k+20
        for i, digit in enumerate(w):
            assert i == 0 or (x != 1 and x % 27 != 20)
            assert int(digit) == x % 2
            x = x//2 if x % 2 == 0 else (3*x+1)//2
        assert x == (1 if v is None else 27*v+20)
        assert (v is None) == (k in (0, 4))
    counts = [0]*10
    for a, b, w, scale in branches(9):
        counts[len(w)] += 1
        assert scale == 3**w.count('1')
        for m in (0, 1, 2, 100, 2**40):
            assert step(a+(m << len(w))) == (b+scale*m, w)
    assert counts[1:] == [0, 0, 1, 2, 4, 8, 13, 21, 35]
    for n in range(100):
        k = (16*64**n-7)//9
        j, w = step(k)
        assert 12*j == 9**(3*n+2)-9 and len(w) == 6*n+6
    print("Verified 36 edges, 100000 indices, branches through depth 9 and 100 peaks.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("k", type=int, nargs="?")
    p.add_argument("--steps", type=int, default=10)
    p.add_argument("--branches", type=int, metavar="DEPTH")
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.check:
        if not __debug__:
            p.error("Run checks with assertions enabled")
        check()
    if args.branches is not None:
        for a, b, w, scale in branches(args.branches):
            print(f"{w:>12}    F({2**len(w)}m + {a}) = {scale}m + {b}")
    k = args.k
    if k is not None:
        if k < 0 or args.steps < 0:
            p.error("Use a nonnegative index and number of steps")
        for _ in range(args.steps):
            j, w = step(k)
            dest = 'done (1)' if j is None else f"{j} ({27*j+20})"
            print(f"{k} ({27*k+20})  --{w}-->  {dest}")
            if j is None:
                break
            k = j
    elif not args.check and args.branches is None:
        p.print_help()


if __name__ == "__main__":
    main()
