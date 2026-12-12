"""Exact first-return cover by odd sources and optimality checks."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")

# Representative index k, first source y, then counts of E before each O.
ROWS = (
    (2, 12629, (8,)),
    (0, 2261, (2, 6)),
    (3, 5717, (0, 7)),
    (6, 82829, (8, 2)),
    (7, 371, (2, 0)),
    (1, 58409525, (14, 4, 4)),
    (4, 155189, (2, 6, 4)),
    (10, 45049925, (14, 2, 3)),
    (13, 56261, (2, 4, 3)),
    (22, 2909, (2, 0, 2)),
    (19, 431237, (8, 0, 1, 3)),
    (46, 127541, (0, 1, 4, 4)),
    (73, 25157, (0, 1, 2, 3)),
)


def check_rows():
    hit = set()
    for k, y, gaps in ROWS:
        h = len(gaps)
        z = 27*k+20
        word = ''.join('E'*g+'O' for g in gaps)
        d = len(word)
        classes = set(range(k, 81, 3**h))
        assert k < 3**h and not hit & classes
        hit.update(classes)
        v, step = z, 27*3**h
        for i, letter in enumerate(word):
            if i:
                assert v > 1 and v%27 != 20 and step%27 == 0
            v *= 2
            step *= 2
            if letter == 'O':
                assert (v-1)%3 == step%3 == 0
                v = (v-1)//3
                step //= 3
        assert (v, step) == (y, 27*2**d)
        assert y%54 == 47 and d <= 25
        assert 27*y <= 2**25*z-1129
        assert Q(2**d, 3**h) <= Q(2**25, 27)
    assert len(hit) == 81


def ancestors(z, max_odd=None, deadline=None):
    """Enumerate first-return words. At most 17 doublings before an O."""
    todo = [(z, (), 0)]
    while todo:
        v, gaps, length = todo.pop()
        for g in range(18):
            d = length+g+1
            if deadline is not None and d > deadline:
                break
            if v%9 in (2, 8):
                u = (2*v-1)//3
                path = gaps+(g,)
                if u%27 == 20:
                    yield u, path
                elif max_odd is None or len(path)<max_odd:
                    todo.append((u, path, d))
            v *= 2
            if v%27 == 20:
                break


def optimality():
    covered = []
    for h in range(1, 5):
        covered.append(sum(bool(next(ancestors(27*k+20, max_odd=h), None))
                           for k in range(3**h)))
    assert covered == [1, 7, 26, 81]
    assert not list(ancestors(533, max_odd=3))
    winner = [(133235950133, (14, 4, 4))]
    assert list(ancestors(107210, deadline=25)) == winner
    assert min(ancestors(47, max_odd=4)) == (58409525, (14, 4, 4))
    print("First-return coverage at odd counts through 1,2,3,4", covered)
    print("Deadline 25 forced at 107210. Sharpness at four odds forced at 47.")


if __name__ == "__main__":
    check_rows()
    optimality()
