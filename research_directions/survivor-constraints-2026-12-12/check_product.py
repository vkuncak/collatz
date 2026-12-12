"""Finite part of the uniform correction bound. Only integer inequalities."""
from fractions import Fraction as Q
from math import comb


def check():
    if not __debug__:
        raise RuntimeError("Do not disable checks with -O")
    assert 3**24 < 2**39 and 3125**8 < 108**8*2**39
    for start, word in [(1800191, "111111111110010000101"),
                        (900092, "00111111110111011100")]:
        assert start % 27 == 20 and word.count("1") == 14
        v = start
        for bit in word:
            assert v % 2 == int(bit)
            v = (3*v+1)//2 if bit == "1" else v//2
        assert v == 4105694
    assert 2**11*879-1 == 1800191 and 4*(2**8*879-1) == 900092
    F = [2]  # interval of three consecutive integers
    total = Q(0)
    for k in range(1, 560):
        all_count = odd_count = k  # possible collisions near a cycle
        for j in range(k+1):
            a = 3**j
            width = 3*a + (a+2**j-1)//2**j
            cap = (2*width+2)//3
            i = ((width-1)//3).bit_length()
            assert 3*2**i >= width
            if i < k:
                cap = min(cap, F[i])
            all_count += min(2*comb(k, j), cap)
            if j:
                odd_count += min(2*comb(k-1, j-1), cap)
        F.append(all_count)
        if k >= 69:
            total += Q(odd_count, 9*2**k)
    # Group k>=560 in forties, including the full first group.
    tail = Q(40*11, 9*2**13)
    print("Finite part, ceiling in millionths:", -(-total*10**6//1))
    print("Tail:", tail)
    assert total < Q(204, 1000)
    assert total+tail < Q(21, 100) < Q(1, 4)-Q(1, 32)
    print("Log product < 21/100 < log(5/4)")


if __name__ == "__main__":
    check()
