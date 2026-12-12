"""Finite examples for README.md. The uniform inverse check is inverse_budget.cpp."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "index-restrictions-2026-12-12"))
from jump import jump, step
from sparse import sparse, P, depth

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def threshold(d):
    return (349*d+699)//700 + 19


def member(d, bits, address):
    """Least k on the shell in the high-valuation class with x=address mod 2^bits."""
    ternary = 3**threshold(d)
    k = 3**d
    k += (-3*pow(4, -1, ternary) - k) % ternary
    modulus = 2**bits
    k += ternary * ((address-27*k-20)*pow(27*ternary, -1, modulus) % modulus)
    assert depth(k) == d and (4*k+3) % ternary == 0
    assert (27*k+20-address) % modulus == 0
    return k


def budget():
    assert min(P.values()) == -1366
    assert (P[364], P[728], P[182]) == (200, 400, 0)
    # Bound six times the greatest intermediate debt.
    constant = 6*(400+117*6+117) + 200*47 + 698*3
    assert constant - 1400*20 <= -1366*6
    assert 1400*349 == 700*698


def mergers():
    for d in range(48, 87):
        k = member(d, 6, 416)
        a = (k-6)//9
        assert 0 < a < k and 9*a+6 == k
        assert sparse(k) and sparse(a)
        m, w = step(k)
        n, v = step(a)
        assert (m, w, v) == (n, "000001", "011100")
        assert m%27 == 19
        if d == 48:
            print(f"Adaptive k={k} and a={a} both land at index {m}")
    print("Checked 39 shell representatives with a smaller adaptive merger")


def descents():
    for r in range(6, 11):
        modulus = 2**(r+2)
        first = 2**r * pow(3, -r, 4) - 1
        m = (first-20)*pow(27, -1, modulus) % modulus
        k = member(80, r+8, 416+576*m)
        a = (k-6)//9
        m, w = step(k)
        assert sparse(k) and sparse(a) and not sparse(m)
        assert w == "000001" and step(a) == (m, "011100")
        z, word = step(m)
        assert word == "1"*r + "00"
        assert a < z < k and sparse(z)
        assert jump(k) == jump(a) == (z, 2, r+8)
        print(f"r={r}, first adaptive descent {k} -> {z}")


def stress():
    for r in range(1, 13):
        k = member(40+8*r, 6*r, -65*pow(17, -1, 64**r))
        assert sparse(k)
        for i in range(r):
            m, rem = divmod(k,64)
            assert rem == 33
            new = 81*m+42
            assert step(k) == (new, "111100")
            assert new > k and sparse(new)
            assert jump(k) == (new, 1, 6)
            k = new
    print("Checked increasing immediate adaptive runs of lengths 1 through 12")


if __name__ == "__main__":
    budget()
    mergers()
    descents()
    stress()
