"""Independent checks by enumerating all profitable reverse paths.

Use Python integers. Reconstruct every survivor of each short full scan.
"""
from functools import lru_cache
import subprocess
import sys

UP = 27767
DOWN = 47468


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def predecessors(x, j, score=0, path=()):
    if score > 0:
        yield score, (x, *path)
    if score+j*UP <= 0:
        return
    yield from predecessors(2*x, j, score-DOWN, (x, *path))
    if j and x % 3 == 2:
        yield from predecessors((2*x-1)//3, j-1, score+UP, (x, *path))


@lru_cache(maxsize=None)
def maximum(y, j):
    return max((s for s, _ in predecessors(y, j)), default=0)


def survivor(x, k, b, J, P, mode):
    if x % 4 != 3 or maximum(x, P):
        return False
    a = k-6
    y = x
    score = h = 0
    word = ''
    for i in range(1, a+b+1):
        if i == a+1:
            h = 0
        odd = y % 2
        word += str(odd)
        h += odd
        score += UP if odd else -DOWN
        y = step(y)
        if score <= 0:
            return False
        if (mode & 2 or i > a) and maximum(y, min(h, J)) > score:
            return False
    return not (mode & 1 and word[:a].lstrip('1').startswith('00'))


def check(binary):
    n = 0
    for k, b in [(10, 6), (12, 7), (14, 9), (16, 10), (17, 12)]:
        for J, P, mode in [(0, 2, 1), (1, 2, 3), (4, 2, 3), (8, 2, 1),
                           (8, 2, 3), (0, 6, 0), (6, 6, 2), (8, 8, 3)]:
            lines = subprocess.check_output(
                [binary, *map(str, [k, b, J, P, mode]), 'list'], text=True).splitlines()
            kept = [x for x in range(3, 1 << k, 4) if survivor(x, k, b, J, P, mode)]
            assert list(map(int, lines[1:])) == kept, (k, b, J, P, mode)
            ns, checksum, _, _, failed = map(int, lines[0].split()[6:11])
            assert ns == len(kept) and checksum == sum(kept) and failed == 0
            n += 1
    print(n, 'complete lists agree')
    print('zero scores at depths one to eight',
          [sum(not maximum(y, j) for y in range(3**j)) for j in range(1, 9)])


if __name__ == '__main__':
    check(sys.argv[1] if len(sys.argv) > 1 else './inverse')
