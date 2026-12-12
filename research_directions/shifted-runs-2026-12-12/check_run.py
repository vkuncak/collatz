"""Direct first-return replays, independent of any table of landing words."""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'odd-landing-2026-12-12'))
from check_universal import canonical_index, landing


def F(k):
    return landing(27*k + 20)//27


def R(j):
    v = F(j)
    while v and v % 128 != 83:
        f = F(v)
        if f >= v:
            return canonical_index(27*f + 20)
        v = f
    return v


def A(q):
    return 8*q - 1


def B(q):
    return 1536*q - 45


def split(j):
    v, a, b = j + 45, 0, 0
    while v % 2 == 0:
        v, a = v//2, a + 1
    while v % 3 == 0:
        v, b = v//3, b + 1
    return a, b, v


if __name__ == '__main__':
    for q in range(1, 10001):
        assert F(A(q)) == F(B(q)) == 9*q - 1
        j, k = B(8*q), B(9*q)
        assert R(j) == k > j
        a, b, w = split(j)
        assert split(k) == (a-3, b+2, w)
    for r in (0, 1, 2, 9, 100, 1000):
        j = B(8**r)
        for _ in range(r):
            j = R(j)
        assert j == B(9**r) and (j+45) % (1536*8)
    assert R(339) == 1107 and split(339) == (7, 1, 1) and split(1107) == (7, 2, 1)
    print("10,000 parameters, six exact exit times through 1000 and the reset at 339 passed.")
