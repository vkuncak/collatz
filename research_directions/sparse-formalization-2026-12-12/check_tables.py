"""Regenerate both packed tables and compare sample counts with Lean's run."""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"
sys.path.insert(0, str(HERE.parent / "index-restrictions-2026-12-12"))
from sparse import M, P, TARGET, survives


def check_packed(module, entries, width):
    code = (LEAN / "Collatz" / "Sparse" / f"{module}.lean").read_text()
    literals = re.findall(r"0x[0-9a-fA-F]+", code)
    assert len(literals) == 1
    assert len(entries) == M and all(0 <= v < 2**width for v in entries)
    value = sum(v << (width*r) for r, v in enumerate(entries))
    assert int(literals[0], 16) == value, module
    print(f"{module} matches all {M} entries ({width} bits each)")


def time_weights():
    w = [512] * M
    for _ in range(27):
        for x in range(2, 2*M+2):
            r = x % M
            if r in TARGET or r in (364, 728):
                continue
            y = (3*x+1)//2 if x % 2 else x//2
            w[r] = max(w[r], (165*w[y % M]*y + 164*x-1)//(164*x))
    return w


if __name__ == "__main__":
    check_packed("Potential", [502-P.get(r, 0) for r in range(M)], 11)
    check_packed("Time", time_weights(), 14)
    counts = [(d, sum(survives(k, d) for k in range(3**d))) for d in range(3, 10)]
    assert str(counts) in (LEAN / "sparse_verification.txt").read_text().splitlines()
    print("Matching sizes", counts)
