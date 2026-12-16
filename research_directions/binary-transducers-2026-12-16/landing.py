"""Check first visits from the exact section, using only the shortcut."""


def jump(j):
    x = 27 * j + 20
    h = 0
    for t in range(1, 1025):
        h += x % 2
        x = (3 * x + 1) // 2 if x % 2 else x // 2
        if x == 1:
            raise AssertionError("unexpected terminal visit")
        if x % 27 == 20:
            return x // 27, t, h
    raise AssertionError("guard exhausted")


def main():
    for n in range(81):
        j = int("10" * n + "1010011", 2)
        for t in (0, 1, 2, 7, 17, 2**64 + 1):
            y, g, h = jump(j + 1024 * 4**n * t)
            assert 4 * y + 3 == 3 * 9**n * (1 + 12 * t)
            assert (g, h) == (2 * n + 10, 2 * n + 2)
    print("486 first visits and their two clocks agree")
    for r in range(80):
        m = next(w for w in range(1, 12, 2)
                 if 2**r * w % 3 == 2 and 3**r * w % 4 == 3)
        j = 128 * ((2**r * m - 2) // 3) + 83
        assert 0 < j < 2**(r+9)
        for t in (0, 1, 2, 2**32 + 1):
            y, g, h = jump(j + 2**(r+9) * t)
            assert (g, h) == (r+9, r+1)
            assert y == (3**r*m - 3) // 4 + 3**h * t
    print("320 visits on full branches at consecutive rise counts agree")
    value = 27
    parities = []
    for _ in range(12000):
        parities.append(value.bit_length() % 2)
        value *= 9
    for length in range(1, 65):
        factors = {tuple(parities[i:i+length])
                   for i in range(len(parities) - length + 1)}
        assert len(factors) == 2 * length
    print("found every predicted length-parity factor through length 64")


if __name__ == "__main__":
    main()
