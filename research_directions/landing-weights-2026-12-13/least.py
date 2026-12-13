"""Smallest source of a landing. See MINIMUM.md for the proof."""
from pathlib import Path
import sys


def read_rules():
    for line in Path(__file__).with_name("rules.tsv").read_text().splitlines()[1:]:
        prefix, bit, depth, residue = line.split()
        yield prefix, int(bit), 3**int(depth), int(residue)


RULES = tuple(read_rules())


def affine(prefix):
    """The prescribed shortcut steps give (a*x+c)/q."""
    a, c, q = 1, 0, 1
    for letter in prefix:
        if letter == "1":
            a, c = 3*a, 3*c+q
        q *= 2
    return a, c, q


def least_section(f):
    """Return the least x in S first landing at 27*f+20, and its word."""
    if f < 0:
        raise ValueError("expected a nonnegative index")
    d, w = 0, 4*f+3
    while w % 3 == 0:
        w //= 3
        d += 1
    p = (1 << d)*w
    for prefix, bit, modulus, residue in RULES:
        if p % modulus == residue:
            a, c, q = affine(prefix)
            x = (q*(3**(3-bit)*p-1)-c)//a
            return x, prefix + "1"*d + "0" + str(bit)
    raise ArithmeticError("incomplete table")


def least_index(f):
    """Minimum k with F(k)=f. F(0)=0 via the terminal state 1."""
    return 0 if f == 0 else least_section(f)[0]//27


if __name__ == "__main__":
    for argument in sys.argv[1:]:
        f = int(argument)
        print(f, "least index", least_index(f), "section source and word", *least_section(f))
