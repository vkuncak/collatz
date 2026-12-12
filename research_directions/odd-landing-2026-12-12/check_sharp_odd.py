"""Integer certificates for the sharp affine bound in SHARP_ODD.md."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")

# (least target, string of doubling counts before each odd inverse)
ROWS = (
    (74, "8"), (20, "26"), (101, "07"),
    (182, "82"), (209, "20"), (128, "264"),
    (371, "243"), (614, "202"), (776, "2623"),
    (1505, "2644"), (290, "2003"), (1019, "2024"),
    (533, "8013"), (1262, "0144"), (1991, "0123"),
    (47, "20034"), (4421, "20013"), (1748, "200324"),
    (8309, "200303"), (2234, "801113"), (15356, "801134"),
    (10496, "202403"), (17057, "202424"), (6122, "200154"),
    (12683, "014213"), (19244, "200133"), (3935, "2003034"),
    (23618, "2003013"), (8795, "2003403"), (28478, "2003424"),
    (14870, "0142323"), (34553, "2024013"), (54236, "2024034"),
    (102350, "20242403"), (161399, "01421323"), (48161, "20013013"),
    (166259, "20013034"), (43301, "200303424"), (220448, "200303403"),
    (397595, "202403013"), (284357, "200342403"), (461504, "012321323"),
    (107210, "2001303424"), (638651, "2001303403"), (1170092, "2003403013"),
)

F = {**dict.fromkeys([1, 7, 10, 16, 19, 25], 2),
     **dict.fromkeys([2, 5, 11, 14, 20, 23], 1),
     **dict.fromkeys([4, 8, 13, 17, 22], 0), 26: -1}
K, B = Q(2**20, 81), Q(-134459, 81)


def upper():
    hit = set()
    for z, code in ROWS:
        h = len(code)
        d = h + sum(map(int, code))
        v, step = z, 27*3**h
        assert z%27 == 20 and z < step and h <= 10 and d <= 29
        residues = set(range(z, 27*3**10, step))
        assert not hit & residues
        hit.update(residues)
        word = ''.join('E'*int(g)+'O' for g in code)
        for j, letter in enumerate(word):
            if j:
                assert v > 1 and v%27 != 20 and step%27 == 0
            v *= 2
            step *= 2
            if letter == 'O':
                assert (v-1)%3 == step%3 == 0
                v = (v-1)//3
                step //= 3
        assert v%54 == 47 and step == 27*2**d
        assert v <= K*z+B and Q(2**d, 3**h) <= K
    assert len(hit) == 3**10
    print(len(ROWS), "disjoint progressions cover all targets")


def lower():
    for a in F:
        for b in range(2):
            v = 14*(3**b*a+b)%27
            assert 2*b-1 <= F[a]-F[v]+2*(v == 20)+(a == v == 26)
    z = 37854101
    target = K*z+B
    assert target == 490035823157 and (4*z+1)%81
    todo = [(z, 0, 0)]
    size, leaves, depth, odd = 0, [], 0, 0
    while todo:
        n, d, h = todo.pop()
        size += 1
        assert h <= 19 and d <= 44
        depth, odd = max(depth, d), max(odd, h)
        slope = Q(2**d, 3**h)
        factor = Q(3, 2)**(F[n%27]-1)
        if d and factor*(n+1) > target+1 and factor*slope >= K:
            continue
        if 2*n%27 != 20:
            todo.append((2*n, d+1, h))
        if n%9 in (2, 8):
            m = (2*n-1)//3
            if m%27 == 20:
                assert h+1 <= 19
                assert m >= target and slope*Q(2, 3) >= K
                if m == target:
                    leaves.append((m, d+1, h+1))
            else:
                todo.append((m, d+1, h+1))
    assert leaves == [(490035823157, 20, 4)]
    print(size, "inverse nodes, depth", depth, "max odd count", odd)


def deadlines():
    # Search until either budget is exhausted. At most 17
    # doublings before each odd inverse, by order 18 modulo 27.
    for z, dmax, hmax in [(3295856, 28, 28), (107210, 18*9, 9)]:
        todo = [(z, 0, 0)]
        while todo:
            n, d, h = todo.pop()
            if d == dmax or h == hmax:
                continue
            if 2*n%27 != 20:
                todo.append((2*n, d+1, h))
            if n%9 in (2, 8):
                v = (2*n-1)//3
                if v%27 != 20:
                    todo.append((v, d+1, h+1))
                else:
                    assert v > K*z+B
        print("No solution at", z, "with budgets", dmax, hmax)


if __name__ == "__main__":
    upper()
    lower()
    deadlines()
