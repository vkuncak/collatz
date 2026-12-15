"""Count first drops beyond k bits with two independent cuts and compare totals."""
from pathlib import Path
import os
import resource
import subprocess

os.environ.setdefault("OMP_NUM_THREADS", "3")


def words(t):
    """Exact survival counts over the whole period using integer powers."""
    counts = [1]
    for i in range(1, t + 1):
        counts = [a + b if 2**i < 3**h else 0
                  for h, (a, b) in enumerate(zip(counts + [0], [0] + counts))]
    return sum(counts)


def date(k, t, a, d):
    line = subprocess.check_output(["./count", *map(str, (k, t, a, d))], text=True)
    m, u, v, w, heads, tails, stored, full, hits, seconds = line.split()
    assert list(map(int, (m, u, v, w))) == [k, t, a, d]
    assert 2 * words(t - 1) - words(t) == int(full)
    return int(hits), [heads, tails, stored, seconds]


def run(k, first, second):
    left = words(k)
    print("k t a d a2 d2 first_drop waiting prefix_pairs suffix_pairs max_group_slots seconds seconds2",
          flush=True)
    for t, ((a, d), (u, v)) in enumerate(zip(first, second, strict=True), k + 1):
        hits, stats = date(k, t, a, d)
        check, verify = date(k, t, u, v)
        assert check == hits
        left -= hits
        print(k, t, a, d, u, v, hits, left, *stats, verify[-1], flush=True)
    return left


if __name__ == '__main__':
    subprocess.run(["./count"], check=True)
    assert words(32) == 41347483 and words(64) == 27542195013871668
    short = run(32, [(t//2+2, 6) for t in range(33, 47)],
                [(t//2+3, 7) for t in range(33, 47)])
    assert short == 16477799
    if Path("screen").is_file():
        # Independent first-drop test with one bit per actual high part.
        direct = subprocess.check_output(["./screen","32","20","11","3"], text=True)
        assert int(direct.split()[5]) == short
    long = run(64, [(35,9),(35,9),(36,10),(36,10),(37,10),(37,11),(38,11),(38,11),(39,11)],
               [(36,8),(36,8),(35,8),(37,8),(36,8),(38,9),(39,10),(39,10),(38,10)])
    assert long == 16277367199623761
    print("peak resident KiB of the largest child on Linux",
          resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
