"""Exact binary cover and independent replays for EXIT.md."""
from fractions import Fraction as Q
from functools import cache

if not __debug__:
    raise RuntimeError("Enable assertions")


def B(q):
    return 1536*q-45


def start(k):
    return 27*k+20


def T(n):
    return (3*n+1)//2 if n % 2 else n//2


def walk(n, steps):
    for _ in range(steps):
        n = T(n)
    return n


def path(n, bits):
    for p in bits:
        assert n % 2 == int(p)
        n = T(n)
    return n


def first(n):
    n = T(n)
    while n != 1 and n % 27 != 20:
        n = T(n)
    return n


def canonical(z):
    h, w = 0, 4*z+1
    while w % 3 == 0:
        w //= 3
        h += 1
    lam = h-3
    if (w << lam) % 3 != 2:
        lam -= 1
    assert lam >= 0
    return 1152*(w << lam)-43


def sample(r, s, ell, delta):
    # Solve the requested low binary digits for an actual positive a.
    period = 2**(2*s+ell+6)
    w0 = pow(3, ell+3+delta, 4)
    residue = 9+2*4**s*(2**(ell+3)*w0-2)*pow(3, -s, period)
    a = residue*pow(3, -2*r-5, period) % period
    assert a % 2 == 1
    X = 3**(2*r+5)*a-7
    x0 = 216*8**r*a-7
    Y0 = start(B(8**r*a))
    assert walk(Y0, 9+3*r) == X
    v = path(X, '0'+'10'*s)
    assert 2*4**s*(v-1) == 3**s*(X-2)
    w, rem = divmod(v+1, 2**(ell+3))
    assert rem == 0 and w % 4 == w0
    z = path(v, '1'*(ell+3)+'0'+str(delta))
    assert z == first(X) and 4*z+1 == 3**(ell+3+delta)*w
    if ell >= s+3:
        assert z > X
    num, den = 9**(r+1)*3**(s+1), 8**(r+1)*4**(s+1)
    if ell+delta:
        y = canonical(z)
        assert y == 72*4**delta*(v+1)-43 and first(y) == z
        assert (y < Y0) == (num < 4**(1-delta)*den)
    if delta and ell >= 4 and s >= 1:
        p = 12*v+8
        assert p % 27 == 20 and p < z == first(p)
        assert z == path(p, '00'+'1'*(ell+3)+'00')
    elif not delta and ell >= 8:
        p = 18*v+2
        assert p % 27 == 20 and p < z == first(p)
        assert z == path(p, '0000'+'1'*ell+'01')
    elif s >= 1 and num*4**8 <= den*3**8:
        assert z < x0


def reset_examples():
    assert Q(729, 512) > 1
    assert 3**7 > 2**11 and 3**9 > 2**14
    assert Q(19683, 2048)*(Q(3, 4)**8*1728+3) < 1728-Q(27, 4)
    count = 0
    for r in (1, 2, 3, 9, 20, 36, 128, 512):
        threshold = 0
        while 9**(r+1)*3**threshold > 8**(r+1)*4**threshold:
            threshold += 1
        for s in sorted({0, 1, threshold-1, threshold, threshold+7}):
            for ell in sorted({0, 1, 3, 4, 7, 8, s+3, 2*s+10}):
                for delta in (0, 1):
                    sample(r, s, ell, delta)
                    count += 1
    print(count, "two-run first returns checked.")


# c, additional steps after the shorter run, exponent and shift in
# 3^max(-d,0) Y = 3^max(d,0) X + K.
ARM = [(6, 1, 0, -3), (3, 0, -1, -14), (2, 1, -1, -23),
       (4, 2, -1, -8), (1, 0, -2, -56)]
INITIAL = tuple((d, k) for c, lag, d, k in ARM)


@cache
def update(d, k, xbit):
    ybit = (xbit+k) % 2
    f = d+ybit-xbit
    twice = (3**(ybit+max(-f, 0)-max(-d, 0))*k
             + ybit*3**max(-f, 0)-xbit*3**max(f, 0))
    assert twice % 2 == 0
    return f, twice//2


def extend(state, xbit):
    return tuple(update(d, k, xbit) for d, k in state)


def binary_cover():
    depth = 21
    counts = [0, 0, 0]

    def visit(state, t):
        if (0, 0) in state:
            counts[0] += 2**(depth-t)
        elif (1, 2) in state and (-1, -2) in state:
            counts[1] += 2**(depth-t)
        elif t == depth:
            counts[2] += 1
        else:
            visit(extend(state, 0), t+1)
            visit(extend(state, 1), t+1)

    for i in range(8):
        if i == 5:  # The word 101 continues the original run.
            continue
        state = INITIAL
        for j in range(3):
            state = extend(state, i >> j & 1)
        visit(state, 3)
    assert counts == [899095, 37683, 898230] and sum(counts) == 7*2**18
    state = INITIAL
    for c in "011010000":
        state = extend(state, int(c))
    assert state[1] == (1, 2) and state[4] == (-1, -2)
    print("Exact meetings, two neighbors, unmarked:", *counts)


def delayed_examples():
    for r in range(1, 25):
        D = 2*r
        p = 2**(D+2)
        a = (6+3*2**D)*pow(3, -D-5, p) % p
        if not a % 3:
            a += p
        assert a % 8 in (2, 6) and a % 3
        X = 3**(D+5)*a-7
        z = path(X, '1'*D+'01')
        assert X > 74*3**D and z == first(X) and z > X
        assert canonical(z) == 192*X+149 > start(B(8**r*a))
        current = {walk(X, i) for i in range(D+1)}
        for c, lag, d, k in ARM:
            y = walk(start(B(8**(r-1)*c*a)), 9+3*(r-1)+lag)
            assert 3**(-d)*y == X+k
            assert current.isdisjoint(walk(y, i) for i in range(D+1))
    print("24 delayed examples checked at both clocks.")


if __name__ == "__main__":
    reset_examples()
    binary_cover()
    delayed_examples()
