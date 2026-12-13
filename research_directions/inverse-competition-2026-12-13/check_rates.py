"""Compare word residues, gated inverse enumeration, and finite record densities."""
from fractions import Fraction
from itertools import product
from math import log2


def first(w, k):
    b = 0
    for u in w[:-1]:
        b += 2*u-1
        if b == k:
            return False
    return True


def numerator(w):
    c = 0
    for i, u in enumerate(w):
        if u:
            c = 3*c + 2**i
    return c


def gates(h, t):
    # Reverse a positive division exponent, retaining all gate residues.
    ans = set()
    for y in range(3**h):
        todo = [(y, h, t)]
        while todo:
            z, r, left = todo.pop()
            if not r:
                ans.add(y)
                break
            for a in range(1, left-r+2):
                v = (z << a) - 1
                if v % 3 == 0:
                    todo.append((v//3, r-1, left-a))
    return ans


def check():
    u, b = {}, {}
    for t in range(1, 14):
        for w in product((0, 1), repeat=t):
            c, h = numerator(w), sum(w)
            p = 3**h
            u.setdefault((h,t),set()).add(c * pow(2**t, -1, p) % p)
            k = 2*h-t
            if k > 0 and first(w, k):
                y = (c-p)*pow(2**t, -1, 9*p) % (9*p)
                assert y % 9 == 8
                b.setdefault((k,h), set()).add((y+1)//9 % p)
    for (h,t), s in u.items():
        if t <= 9 and h <= 6:
            assert s == gates(h,t)
        for (q,r), v in u.items():
            if t+r <= 13:
                assert len(s)*len(v) <= len(u[h+q,t+r])
    d = {}
    for (k,h), s in sorted(b.items()):
        t = 2*h-k
        assert len(s) <= 9*len(u[h,t])
        new = sum(all(y % (3**j) not in b[k,j] for j in range(k,h)) for y in s)
        d[k,h] = d.get((k,h-1),0) + Fraction(new,2**t)
    for (k,h), a in d.items():
        for (l,q), z in d.items():
            if (k+l,h+q) in d:
                assert d[k+l,h+q] >= a*z
    print(len(u), "word counts and",len(d),"truncated record densities checked")


def constants():
    # Numerical illustration only. The limits follow from the proofs.
    a, b = 0.5, 1.0
    for _ in range(52):
        p = (a+b)/2
        if -p*log2(p)-(1-p)*log2(1-p) > p*log2(3):
            a = p
        else:
            b = p
    print("p, odd rate, record rate", p, 3*2**(-1/p), (3**p/2)**(1/(2*p-1)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
    constants()
