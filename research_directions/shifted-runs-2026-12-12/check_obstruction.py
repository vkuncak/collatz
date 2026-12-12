"""Illustrate the proof of OBSTRUCTION.md with exact arithmetic and direct T steps."""
from fractions import Fraction as Q
from math import lcm, gcd

if not __debug__:
    raise RuntimeError("Enable assertions")


def val(x, p):
    """p-adic valuation of a nonzero integer or rational."""
    assert x != 0
    n, d = abs(x.numerator), x.denominator
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def mod(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def landing(k):
    """Compute the ordinary first landing. Also return the actual parity word."""
    x = 27*k + 20
    word = []
    while True:
        b = x % 2
        word.append(str(b))
        x = (3*x+1)//2 if b else x//2
        if x == 1 or x % 27 == 20:
            return x//27, ''.join(word)


def phases(primes, lam):
    m = lcm(*(p-1 for p in primes if p > 3))
    g = lam+9
    bits = [1] + [0]*(m-1)
    slopes = [Q(3**(lam+1+b), 2**g) for b in bits]
    assert min(slopes) > 2
    S = Q(1)
    offset = Q(0)
    for s in slopes:
        S, offset = S*s, s*offset + Q(19, 12)
    assert S == Q(3**(m*(lam+1)+1), 2**(m*g))
    for p in primes:
        assert gcd(S.denominator - S.numerator, p) == 1
        if p > 3:
            assert mod(S, p) == 3
    z = offset/(1-S)
    alpha = []
    for s, b in zip(slopes, bits):
        x = z-Q(7, 3)
        assert z < 0 and mod(x, 128) == 83
        assert all(x.denominator % p for p in primes)
        w = (3*x+7)/2**(lam+7)
        assert mod(w * 3**(lam+b+3), 4) == 1
        alpha.append(x)
        z = s*z + Q(19, 12)
    assert z == alpha[0]+Q(7, 3)
    return alpha, bits, slopes


def example(primes, lam, steps):
    alpha, bits, slopes = phases(primes, lam)
    m = len(bits)
    old = phases(primes, lam-3)[0]
    assert all(max(old) < x < -Q(7, 3) for x in alpha)
    guard = 2**10 * 3**4
    for p in primes:
        if p > 3:
            guard *= p

    def profile(x):
        return (mod(x, guard), tuple(val(z, p) for p in primes for z in
               (3*x+7, 4*x+3, x, x*x+2*x+5, x-old[0], x+Q(7, 3))))

    # One possible profile-dependent rank, increasing with bit length
    # within each profile. The general theorem allows any ordered rank.
    def rank(x):
        residue, vals = profile(x)
        return (1+residue)*x.bit_length()+sum(vals)

    local = [profile(x) for x in alpha]
    # For this example simply use a generous common precision.
    base = 1
    for p in primes:
        e = 3 + max([val(guard, p), lam+9 if p == 2 else 0] +
                    [val(a-old[0], p) for a in alpha] +
                    [val(z, p) for a in alpha for z in
                     (a, 3*a+7, 4*a+3, a*a+2*a+5, a+Q(7, 3))])
        base *= p**e
    stride = base * 2**((lam+9)*steps)
    X = 4*stride
    starts = [[mod(a, stride)+j*stride for j in range(4, 8)] for a in alpha]
    assert all(X <= k < 2*X for group in starts for k in group)
    i0 = min(range(m), key=lambda i: max(map(rank, starts[i])))
    for i, group in enumerate(starts):
        for start in group:
            k = start
            for j in range(steps+1):
                t = (i+j) % m
                assert k%128 == 83 and profile(k) == local[t]
                f, word = landing(k)
                assert word == '1000000' + '1'*lam + '0' + str(bits[t])
                assert f == slopes[t]*(k+Q(7, 3))-Q(3, 4) and f > 2*k
                # k and its next index (when j<steps) are therefore
                # in H. Both normalizations leave the next index alone.
                if i == i0:
                    assert rank(k) >= rank(start)
                if j < steps:
                    k = f
            assert k**5 >= start**6
    print("primes", primes, "period", m, "lambda", lam,
          "steps", steps, "checked starts", 4*m, "X bits", X.bit_length())


if __name__ == "__main__":
    example([2, 3], 32, 12)
    example([2, 3, 5, 7, 13], 32, 36)
