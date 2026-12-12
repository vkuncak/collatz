"""Replay shifted bridges. Check (2)–(4) exactly, without testing an asymptotic cutoff."""
from fractions import Fraction as Q
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def twos(n):
    return (n & -n).bit_length()-1


def threes(n):
    e = 0
    while n % 3 == 0:
        e += 1
        n //= 3
    return e


def norm(n):
    assert n > 0
    return (1 << twos(n))*3**threes(n)


def walk(x, horizon):
    values, odd = [x], [0]
    for i in range(horizon):
        odd.append(odd[-1] + x % 2)
        x = (3*x+1 if x%2 else x)//2
        values.append(x)
    return values, odd


def check(values, odd, marks):
    last = marks[-1]
    u = [values[t]+1 for t in marks]
    z = [(1 << t)*v*3**(odd[last]-odd[t]) for v, t in zip(u, marks)]
    real, local = z[0], Q(u[0], prod(norm(v) for v in u))
    for i, (t, end) in enumerate(zip(marks, marks[1:])):
        a = twos(u[i])
        start = t+a
        assert end > start and values[start]%2 == 0
        assert values[start]+1 == 3**a * (u[i] >> a)
        d, b = end-start, odd[end]-odd[start]
        powers = [3**(odd[end]-odd[j]) for j in range(start, end+1)]
        peak = max(powers[j] << j for j in range(d+1))  # 2^d times peak multiplier
        c = sum(powers[j+1] << j for j in range(d) if not values[start+j]%2)
        assert 0 < 2*c <= (d-b)*peak
        assert (u[i+1] << (a+d)) == 3**(a+b)*u[i] + (c << a)
        gap = z[i+1]-z[i]
        assert gap == (c << start)*3**(odd[last]-odd[end])
        assert twos(z[i+1])-twos(z[i]) == d+twos(u[i+1])
        real *= gap
        local *= Q(c, 1 << d)
    assert Q(real, prod(norm(v) for v in z)) == local
    return len(marks)-1


def main():
    windows = bridges = overhangs = 0
    for x in [*range(1, 1001), *((1 << k)-1 for k in range(3, 122))]:
        h = 80 + x.bit_length()
        v, o = walk(x, h)
        all_starts = [0] + [t for t in range(1, h) if v[t]%2 and v[t-1]%2 == 0]
        selected = sorted(all_starts[1:], key=lambda i: norm(v[i]+1), reverse=True)
        for m in (all_starts, all_starts[1::3], [0]+sorted(selected[:5]), [0, h]):
            if not m or (len(m)>1 and m[1] <= twos(v[m[0]]+1)+m[0]):
                continue
            bridges += check(v, o, m)
            windows += 1
            overhangs += m[-1] + twos(v[m[-1]]+1) > h
    print(windows, "selections,", bridges, "bridges,", overhangs, "runs past the endpoint")


if __name__ == "__main__":
    main()
