#!/usr/bin/env python3
"""Exact checks of THREE.md's finite table and sample replays of its run laws."""


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


def word(n, length):
    bits = ''
    for _ in range(length):
        bits += str(n % 2)
        n = step(n)
    return bits, n


def follow(n, bits):
    actual, end = word(n, len(bits))
    assert actual == bits
    return end


def table():
    rows = (
        ('1010000', 'OOEEE', 1, -17, 4),
        ('1010001', 'EEOOE', 3, 5, 4),
        ('101010000', 'O', 9, -73, 256),
        ('101010001', 'EEOOEOE', 3, 5, 4),
        ('10101001', 'EEEE', 81, 239, 16),
    )
    for bits, inverse, a, b, c in rows:
        assert bits.count('1') >= inverse.count('O')
        period = 27 << len(bits)
        u0, = [u for u in range(16, period, 27)
               if word(u, len(bits))[0] == bits]
        assert a < 8*c and a*43+b > 0 and (8*c-a)*43 > b
        for u in (u0, u0+period):
            n = y = follow(u, bits)
            for letter in inverse:
                if letter == 'O':
                    assert y % 3 == 2
                    y = (2*y-1)//3
                else:
                    y *= 2
            assert 0 < y < 8*u and y % 27 == 20 and c*y == a*u+b
            assert follow(y, ''.join('1' if m == 'O' else '0'
                                     for m in inverse[::-1])) == n
    print('Five inverse certificates checked.')


def replay(row, r, w):
    a = (w << r) - 1
    u = a if row == 'A' else (4*a-1)//3
    x = 8*u
    assert u % 27 == 16 and u % 2 == 1 and x % 27 == 20
    assert u % 64 == 63 if row == 'A' else u % 512 == 169
    assert follow(u, '' if row == 'A' else '10') == a
    assert w % 2 == 1 and 3**r*w % 4 == 3

    def z(k):
        numerator = 3**(r+1-2*k)*w-1
        assert numerator % 4 == 0
        return numerator//4

    n = x
    for i in range(3 + (0 if row == 'A' else 2) + r + 2):
        if i:
            assert n != 1 and n % 27 != 20
        n = step(n)
    assert n == z(0) and n >= x
    for k in range(1, (r+1)//2+1):
        assert z(k-1) == 9*z(k)+2
        if k == 1:
            y = (u-3)//2 if row == 'A' else 6*u-22
            bits = ('0' if row == 'A' else '00000')+'1'*(r-2)+'01'
        elif 2*k+1 <= r:
            y = 16*(9*(w << (r-2*k-1))-1)
            bits = '0000'+'1'*(r-2*k-1)+'00'
        else:
            assert 0 <= z(k) and 72*z(k)+50 < x
            continue
        assert 0 < y < x and y % 27 == 20 and follow(y, bits) == z(k)
    if row == 'A':
        y = 6*u+5
        assert y % 27 == 20 and 0 < y < x
        assert follow(y, '1'*(r+1)+'01') == z(-1) == 9*z(0)+2


def samples():
    count = 0
    for row, lower, residue, modulus, shift in (
            ('A', 6, 17, 27, 0), ('B', 7, 53, 81, 2)):
        for r in range(lower, 81):
            w0 = residue*pow(2, -r-shift, modulus) % modulus
            for w in range(w0, w0 + 8*modulus, modulus):
                if 3**r*w % 4 == 3:
                    replay(row, r, w)
                    count += 1
    print(count, 'sample first returns and companion families replayed.')


if __name__ == '__main__':
    table()
    samples()
