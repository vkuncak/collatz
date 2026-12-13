"""Short checks of the inverse exit and the least-source search in STRIP.md."""
from check_double import record

if not __debug__:
    raise RuntimeError("Enable assertions")


def inverse(m):
    if m == 0:
        return 0
    a, b = 2*m-1, 1
    while a % 3 == 0:
        a //= 3
        b *= 4
    return (b*a+1)//3 if a % 3 == 2 else 0


def least(m, k, bound):
    z = inverse(inverse(m))
    assert z > 1
    L = k-2
    candidates = {(9*z-1, 0)}
    ceiling = (9*bound-1)*2**L
    found = False
    while candidates:
        nxt = set()
        for y, b in candidates:
            if y > ceiling:
                continue
            if b >= L and (y+2**L) % 9 == 0:
                if y < ceiling:
                    return False
                found = True
                continue
            for c in range(min(L+17, b+1)+1):
                v, rem = divmod(4*y-2**c, 3)
                if not rem and v % 3:
                    assert 6*y <= 5*v and 3*v < 4*y
                    nxt.add((v, c))
        candidates = nxt
    return found


def main():
    for L in range(18):
        for y in range(27):
            if y % 3:
                assert sum((4*y-2**(L+w)+3*2**L) % 27 == 0
                           for w in range(18)) == 1
    print("All 324 exit congruences checked")
    seen = [set() for _ in range(11)]
    for n in range(1, 4097):
        m, bal, low = n, 0, 0
        for k in range(1, 11):
            m, word = record(m)
            if not m:
                break
            for bit in word:
                bal += 1 if bit == "1" else -1
                low = min(low, bal)
            assert bal == k
            if m not in seen[k]:
                seen[k].add(m)
                assert low >= -17
                if k >= 3:
                    assert least(m, k, n)
    print("Least sources through 4096 for k=1,...,10", [len(s) for s in seen[1:]])


if __name__ == "__main__":
    main()
