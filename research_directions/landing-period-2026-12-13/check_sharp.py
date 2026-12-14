"""Small independent examples for SHARP.md. No external dependencies."""
from fractions import Fraction

def sample(n):
    """Take the smallest nonnegative solution for d."""
    r = 2*n + 4
    modulus = 2**(r+2)
    d = ((2**r - 3**(n+2) - 2) * pow(3**(n+3), -1, modulus)) % modulus
    c = 9 + 27*d
    x = 2*(1 + 4**n*c)
    w = 1 + 3**n*c
    bits = "0" + n*"10" + r*"1" + "00"
    values = [x]
    for b in bits:
        z = values[-1]
        assert z % 2 == int(b)
        values.append((3*z+1)//2 if z % 2 else z//2)
    y = values[-1]
    assert [i for i, z in enumerate(values) if z % 27 == 20] == [0, len(bits)]
    assert values[2*n+1] == w == min(values)
    B = 2**len(bits)*y
    A = 3**bits.count("1")*x
    a, b = Fraction(3,4)**n, Fraction(2,3)**r
    assert Fraction(B,A) == (w+1-b)/(w-1+a)
    correction = Fraction((w+1)*(B-A), B)
    assert 2*(1-a) <= correction < 2
    return x, w, y, len(bits), correction

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print("n steps x_bits minimum_bits normalized_correction")
    for n in [1, 2, 5, 10, 50, 100]:
        x, w, y, length, ratio = sample(n)
        print(n, length, x.bit_length(), w.bit_length(), f"{float(ratio):.14f}")
        if n == 1:
            print(f"First example has x={x}, minimum={w}, endpoint={y}")
    for D in (181500000000, 1113020000000):
        print("Gap above 1 /", D, "requires at least", (2**71-1)//(2*D) + 1, "visits")
