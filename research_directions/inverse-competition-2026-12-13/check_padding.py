"""Check the numeral test against positive inverse trees and realize all short factors."""
from itertools import product


def words(length):
    return product((0, 1), repeat=length)


def numerator(word):
    d = 0
    for i, bit in enumerate(word):
        d = 3*d if bit else d + (1 << i)
    return d


def record(word):
    b = 0
    for bit in reversed(word):
        b += 2*bit - 1
        if b <= 0:
            return False
    return True


def lift(word):
    modulus = 1 << len(word)
    n = -numerator(word) * pow(9 * 3**sum(word), -1, modulus) % modulus
    x = y = 9*(n or modulus)-1
    for bit in word:
        assert y % 2 == bit
        y = (3*y+1)//2 if bit else y//2
        assert y > x
    return x, y


def smaller(y, k, x, limit, first):
    """Search back from y. Include the first impossible zero count 2d."""
    todo = [(y, 0, 0)]
    while todo:
        z, b, zeros = todo.pop()
        if b == k and z < x:
            return True
        if zeros < limit and (not first or b > 1):
            todo.append((2*z, b-1, zeros+1))
        if b + zeros < k + limit and z % 3 == 2:
            todo.append(((2*z-1)//3, b+1, zeros))
    return False


def main():
    tests = rivals = factors = 0
    for size in range(1, 9):
        for w in words(size):
            d = w.count(0)
            if w[0] or d > 4:
                continue
            full = (1,)*(3*d) + w
            x, y = lift(full)
            for first in (False, True):
                if first and not record(w):
                    continue
                losses = [v for v in words(size)
                          if v.count(0) < d and numerator(w) == numerator(v)
                          and (not first or record(v))]
                assert bool(losses) == smaller(y, sum(full)-d, x, 2*d, first)
                for v in losses:
                    r = d-v.count(0)
                    a = (x+1)*3**r//4**r-1
                    assert 0 < a < x and (a+1) % 9 == 0
                    for bit in (1,)*(3*d-2*r) + v:
                        assert a % 2 == bit
                        a = (3*a+1)//2 if bit else a//2
                    assert a == y
                tests += 1
                rivals += bool(losses)
    for m in range(1, 10):
        for u in words(m):
            w = (0,) + (1,)*(2*m) + u + (1,)*(m+1)
            full = (1,)*(3*m+3) + w
            assert len(full) == 7*m+5 and record(full)
            assert numerator(w) % 2 and numerator(w) < 3**(sum(w)+1)
            lift(full)
            factors += 1
    print(f"{tests} inverse comparisons ({rivals} losses), {factors} embedded words")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
