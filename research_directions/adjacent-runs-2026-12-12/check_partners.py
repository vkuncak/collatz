"""Check the finite words and sample adaptive returns from PARTNERS.md."""
from pathlib import Path
import sys

RESEARCH = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(RESEARCH / "index-restrictions-2026-12-12"))
from sparse import TARGET, sparse
from jump import jump, step

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def shortcut(v):
    return (3*v+1)//2 if v % 2 else v//2


def orbit(v, n):
    rows = [v]
    for _ in range(n):
        rows.append(shortcut(rows[-1]))
    return rows


def parity(rows):
    return "".join(str(v % 2) for v in rows[:-1])


def residues(v, word):
    rows = []
    for b in map(int, word):
        v = (3**b*v+b)*365 % 729
        rows.append(v)
    return rows


def affine(word):
    a, b, d = 1, 0, 1
    for bit in map(int, word):
        a, b, d = 3**bit*a, 3**bit*b+bit*d, 2*d
    return a, b, d


def finite_checks():
    assert TARGET == {182, 263, 425, 506, 668, 722}
    assert 18808-698*4-1400*18 == -9184 < 6*(-1366)
    assert affine("1111101") == (729, 697, 128)
    assert affine("110000000001") == (27, 2063, 4096)
    assert affine("00100") == (3, 4, 32)
    assert residues(182, "1111101") == [638, 593, 161, 242, 728, 364, 182]
    assert residues(182, "00100") == [91, 410, 251, 490, 245]
    assert residues(182, "1100000000010") == [
        638, 593, 661, 695, 712, 356, 178, 89, 409, 569, 649, 245, 487]
    assert residues(182, "101100110100100") == [
        638, 319, 479, 719, 724, 362, 179, 269, 499, 20, 10, 5, 8, 4, 2]
    assert residues(487, "10") == residues(1, "10") == [2, 1]
    assert residues(2, "01") == [1, 2]
    assert residues(1, "1111111") == [2, 368, 188, 647, 242, 728, 728]
    assert residues(2, "0011111") == [1, 365, 548, 458, 323, 485, 728]
    assert residues(728, "100") == residues(728, "101") == [728, 364, 182]
    assert parity(orbit(227, 15)) == "110000000001010"
    assert parity(orbit(25, 15)) == "101100110100100"
    assert orbit(227, 15)[-1] == 1 and orbit(25, 15)[-1] == 2
    print("Checked the affine words, anchor paths and residue transitions.")


def member(d, word):
    """Least point on the designated shell with this parity prefix."""
    q = (349*d+699)//700 + 19
    m = 3**q
    a, b, power = affine(word)
    assert power <= 2*3**(d-q)
    address = -b*pow(a, -1, power) % power
    k = 3**d
    k += (-3*pow(4, -1, m)-k) % m
    k += m*((address-27*k-20)*pow(27*m, -1, power) % power)
    assert 3**d <= k < 3**(d+1) and (4*k+3) % m == 0
    assert parity(orbit(27*k+20, len(word))) == word
    return k


def examples():
    for h in range(1, 25):
        r = (1283+83*h+116)//117
        word = "1100000000010" + "10"*h + "1"*r + "00"
        n = len(word)
        d = 80+4*h
        k = member(d, word)
        a, b, c = (k-6)//9, (k-60)//81, (9*k-69)//128
        x, y, z, w = (27*i+20 for i in (k, a, b, c))
        assert x == 9*y+2 == 81*z+20 and 128*w == 9*x+517
        assert 0 < b < c < a < k and all(sparse(i) for i in (k, a, b, c))
        assert step(b) == (c, "1111101") and jump(b) == (c, 1, 7)
        X, Y, W = orbit(x, n), orbit(y, n), orbit(w, n-7)
        assert X[12] == W[5] and X[-1] == Y[-1] == W[-1]
        assert set(X) & set(Y) == {X[-1]}
        assert X[-1] not in X[:-1] and Y[-1] not in Y[:-1]
        assert parity(Y) == "101100110100100"+"01"*(h-1)+"00"+"1"*(r-2)+"01"
        result = (X[-1]-20)//27
        assert X[-1] == 27*result+20 and 0 < result < k and X[-1]*4 < x
        assert jump(k) == (result, 2, n)
        assert jump(a) == (result, 3, n)
        assert jump(c) == (result, 1, n-7)
        if h == 1:
            print(f"d={d}, h={h}, r={r}, N={n}, k={k}, G(k)={result}")
    print("Checked 24 simultaneous descents and exact first-meeting clocks.")


if __name__ == "__main__":
    finite_checks()
    examples()
