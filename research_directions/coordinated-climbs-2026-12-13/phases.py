"""Integer certificates that every interval of the required width is hit.
Run python3 -B phases.py. Requires a C++17 compiler. See PHASES.md.
"""
from math import prod
from pathlib import Path
from struct import Struct
import subprocess
import tempfile
from itertools import product

B = 516


def certify(exe, n, m=0):
    assert 1 <= n <= 7 and m >= 0
    Q = 1 << (B*n)
    K = 1 << (3*n+2)
    rows = []
    for j in range(n):
        r = (-(1 << (B*j+2))*pow(3, -m-(B-1)*j-2, Q)) % Q
        for _ in range(512):
            rows.append(r >> (B*n-64))
            r = (2*r + (r % 3)*pow(Q, -1, 3)*Q) % (3*Q) // 3
    # Independent check of the exact residue calculation.
    for a, top in enumerate(rows):
        j, i = divmod(a, 512)
        d = (-(1 << (B*j+i+2))*pow(3, -m-(B-1)*j-i-2, Q)) % Q
        assert d >> (B*n-64) == top
    data = Struct(f"={len(rows)}Q").pack(*rows)
    reply = subprocess.run([exe, str(n)], input=data, capture_output=True, check=True)
    record = Struct(f"={n}Q")
    assert len(reply.stdout) == record.size*(K-1)
    total = sum(prod(row)**2 for row in record.iter_unpack(reply.stdout))
    # Each entry bounds the squared amplitude times (512*32768)^2.
    lhs = 81*K**3*total
    rhs = (512*32768)**(4*n)
    return K-1, lhs, rhs


def short(n):
    """For n=1,2 the uniform fourth moment test loses too much. Sort a subset."""
    Q = 1 << (B*n)
    choices = 512 if n == 1 else 64
    rows = [[(-(1 << (B*j+i))*pow(3, -(B-1)*j-i, Q)) % Q
             for i in range(2, 2+choices)] for j in range(n)]
    points = sorted(sum(a) % Q for a in product(*rows))
    gap = max(y-x for x, y in zip(points, points[1:]+[Q+points[0]]))
    width = Q >> (3*n+1)
    assert gap < width
    print(n, len(points), (10**6*gap+width-1)//width)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"rows"
        src = Path(__file__).with_name("phases.cpp")
        subprocess.run(["c++", "-O3", "-std=c++17", "-Wall", "-Wextra",
                        src, "-o", exe], check=True)
        print("n  sorted points  ceil(10^6 * largest gap / width)")
        short(1)
        short(2)
        print("n  frequencies  ceil(10^6 * ratio)  ratio < 1  exact numerator / denominator")
        for n in range(3, 7):
            f, a, b = certify(exe, n)
            assert a < b
            print(n, f, (10**6*a+b-1)//b, a < b, f"{a} / {b}", flush=True)
