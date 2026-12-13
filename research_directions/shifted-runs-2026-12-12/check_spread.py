"""Produce real starts and verify raw, landing and compressed paths separately."""
from check_window import distinct
from check_switches import twos, threes
from check_run import F, R, split

if not __debug__:
    raise RuntimeError("Enable assertions")


def word(k):
    parts = []
    for j in range(1 << k):
        parts.append('1'*7 + '0')
        for bit in format(j, f'0{k}b'):
            parts.extend('1'*q+'0' for q in ((4, 5) if bit == '0' else (5, 4)))
    return ''.join(parts)


def lift(bits):
    # Affine numerator of the whole word, computed modulo 2^length.
    modulus = 1 << len(bits)
    c, h = 0, 0
    for i, b in enumerate(bits):
        if b == '1':
            c = (3*c + (1 << i)) % modulus
            h += 1
    low = -c * pow(3, -h, modulus) % modulus
    return modulus + low + ((101-low-modulus)*pow(modulus, -1, 243) % 243)*modulus


def check(k):
    raw = word(k)
    w = 8 + 11*k
    assert len(raw) == w << k
    assert distinct(raw, 2*w) == len(raw)-2*w+1
    bits = raw + '11110'*2
    x = lift(bits)
    assert x % 243 == 101 and 2**len(bits) <= x < 244 * 2**len(bits)
    y, landings = x, []
    for i, b in enumerate(bits):
        assert y % 2 == int(b)
        if i <= len(raw)+1:
            assert twos(y+1) <= 7 and threes(y+1) <= 8
            assert twos(y+7) <= 5 and threes(y+7) <= 3
            if y % 27 == 20:
                landings.append((y-20)//27)
        y = (3*y+1)//2 if b == '1' else y//2
        assert y > x
    assert len(landings) == raw.count('0')+1
    prev = None
    for a, b in zip(landings, landings[1:]):
        assert F(a) == b > a
        assert twos(a+1) == 1 and threes(a) == 1
        j = 192*a+147
        assert j%128 == 83 and F(j) == b and split(j)[:2] == (7, 1)
        if prev is not None:
            assert R(prev) == j > prev
        prev = j
    print(k, len(raw), x.bit_length(), len(landings)-1, len(landings)-2)


if __name__ == "__main__":
    print("k raw_bits start_bit_length F_increases R_increases")
    for k in range(1, 8):
        check(k)
