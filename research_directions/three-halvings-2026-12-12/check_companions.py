"""Finite checks for COMPANIONS.md. Python 3, no dependencies."""


def advance(d, b, x):
    """Current states satisfy 3^(-d)_+ X = 3^(d)_+ Y + b."""
    y = (x-b) % 2
    f = d+x-y
    e = x+max(-f, 0)-max(-d, 0)
    assert e in (0, 1)
    c = 3**e*b+3**max(-f, 0)*x-3**max(f, 0)*y
    assert c % 2 == 0
    return f, c//2, y


def start(k):
    assert k > 0 or k == -1
    return (2*k, (9**k-1)//4) if k > 0 else (-2, -2)


def follow(d, b, bits):
    other = ""
    for x in bits:
        d, b, y = advance(d, b, int(x))
        other += str(y)
    return d, b, other


def short():
    rows = (
        (1, '0'*4, '0111'), (2, '0'*10, '0011010011'),
        (3, '0'*14, '01001010111001'),
        (4, '11'+'0'*15, '11011110110110100'),
        (5, '0'*7+'1'+'0'*14, '0110010111101001011001'),
        (-1, '0111', '0000'))
    for k, w, v in rows:
        sign = 1 if k == -1 else -1
        assert follow(*start(k), w) == (sign, 2*sign, v)
        for _, longer, _ in rows:
            if len(longer) > len(w) and longer.startswith(w):
                assert sign == -1 and longer[len(w):len(w)+2] == '00'
        for h in range(25):
            t = '1'*h
            p, q = ('00', '01') if sign == 1 else ('01', '00')
            assert follow(*start(k), w+t+p) == (0, 0, v+t+q)
            assert follow(*start(k), w+t+q) == (2*sign, 2*sign, v+t+p)
    print("Six entry classes, disjoint successes and both exits checked.")


def valuation(n):
    assert n
    return (n & -n).bit_length()-1


def steer(k, bits):
    d, b, _ = follow(*start(k), bits)
    if d == b == 0:
        return ''
    m, out = len(bits), ''

    def choose(y):
        nonlocal d, b, out
        x = (y+b) % 2
        d, b, t = advance(d, b, x)
        out += str(x)
        assert t == y

    # Orient with Q = 3^d P + b, d positive. choose() always
    # takes a bit of the original companion, so swap when needed.
    flip = d < 0

    def pbit(p):
        choose((p+b) % 2 if flip else p)

    while d:
        f, c = (-d, -b) if flip else (d, b)
        if (f, c) == (1, 1):
            for p in (0, 0, 1, 1):
                pbit(p)
            assert d == 0 and abs(b) == 1
            break
        delta = 3**f-1
        w = valuation(delta)
        residue = int(c % (2 << w) == 0)
        h = valuation(delta*residue+c)
        assert h <= w
        for j in range(h):
            pbit((residue >> j) & 1)
        if abs(d) == 1 and d == b:
            continue
        pbit(1)
        assert abs(d) == f-1
    assert b and len(out) <= 4*(m+2*abs(k))+3, (k,bits,out,d,b)
    while abs(b) > 1:
        gap = abs(b)
        # Smaller even, or larger even when gap == 1 modulo 4.
        if gap % 2 == 0:
            choose(0)
        else:
            larger_even = gap % 4 == 1
            y_even = larger_even == (b < 0)
            choose(0 if y_even else 1)
            choose(1 if y_even else 0)
        assert d == 0 and 0 < 5*abs(b) <= 4*gap
    choose(int(b < 0))
    assert abs(d) == 1 and b == 2*d
    assert len(out) <= 40*abs(k)+24*m+24
    return out


def checks():
    cnt = 0
    for k in [-1, *range(1, 33)]:
        for s in range(48):
            prefix = '1'*s+'0'
            ext = steer(k, prefix)
            d, b, _ = follow(*start(k), prefix+ext)
            assert d in (-1, 1) and b == 2*d
            u = '00' if d == 1 else '01'
            assert follow(*start(k), prefix+ext+'1'*s+u)[:2] == (0, 0)
            cnt += 1
    assert 1585*585*15 < 14*1000**2
    assert 2**(4096//15-10) > (2*4096)**15
    print(f"{cnt} controlled extensions checked, with numerical inequalities.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    short()
    checks()
