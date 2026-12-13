"""Exhaustive checks of finite-word and divisibility identities."""

from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def affine(w):
    h = c = 0
    for i, p in enumerate(w):
        if p:
            h += 1
            c = 3*c + 2**i
    return 3**h, c


def check(w):
    length = len(w)
    order = None
    count = 1
    result = 0
    for ell in range(1, length + 1):
        old = count
        count = len({w[i:i+ell] for i in range(length+1-ell)})
        if count <= old and order is None:
            order = ell-1
            vertices = [w[i:i+order] for i in range(length+1-order)]
            visits = {}
            for k, v in enumerate(vertices):
                visits.setdefault(v, []).append(k)
            repeat = [(a[0], a[-1], a[1]-a[0]) for a in visits.values() if len(a)>1]
            assert repeat
            a, _, r = min(repeat)
            b = length-order-max(y for x, y, q in repeat)
        if count == length+1-ell:
            break
        if order is None:
            assert count > ell
            continue
        assert count == a+b+r and length-a-b >= ell+r
        v = w[a:length-b]
        assert v[r:] == v[:-r]
        result += 1
        if result == 1:
            p, offs = affine(w)
            n = (-offs*pow(p, -1, 2**length)) % (2**length) or 2**length
            m, u = affine(w[:a])
            y, rem = divmod(m*n+u, 2**a)
            assert rem == 0
            slope, c = affine(v[:r])
            gap = (slope-2**r)*y + c
            assert gap % (2**len(v)) == 0
            if gap:
                assert 2**length <= (n+1)*3**count
    return result


if __name__ == '__main__':
    print(sum(check(w) for n in range(1, 15) for w in product((0, 1), repeat=n)),
          'word and factor-length pairs with a plateau and a repeated factor')
