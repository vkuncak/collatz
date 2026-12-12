"""Reproduce the integer certificate in lean/Collatz/Residues.lean.

Run without arguments to check the file, or pass --emit to print the
replacement hex literal to stdout. The Lean proof checks all inequalities
independently, so the generator is outside the trusted proof.
"""

import argparse
from pathlib import Path

M = 729
TARGET = {182, 263, 425, 506, 668, 722}
# 728 stays fixed on odd steps, then exits via 364. Lean uses a separate
# countdown there. Both exceptional ranks are bounded by 4*x.
EXEMPT = TARGET | {364, 728}
LEAN = Path(__file__).resolve().parents[2] / "lean" / "Collatz" / "Residues.lean"


def shortcut(x):
    return x // 2 if x % 2 == 0 else (3*x + 1) // 2


def generate():
    """Relax the strict linear rank inequalities in increasing input order."""
    weights = [4] * M
    # The first 2*M integers above one represent every residue and parity.
    # For a fixed residue and parity, T(x)/x is constant or decreasing.
    # It therefore suffices to use the smallest such x in each update.
    for sweep in range(1, 1001):
        changed = False
        for x in range(2, 2*M + 2):
            u = x % M
            if u in EXEMPT:
                continue
            y = shortcut(x)
            need = weights[y % M] * y // x + 1
            if need > weights[u]:
                weights[u] = need
                changed = True
        if not changed:
            return weights, sweep
    raise RuntimeError("Weights did not stabilize in 1000 sweeps")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print the packed Lean literal")
    args = parser.parse_args()
    weights, sweeps = generate()
    if max(weights) >= 2**10:
        raise ValueError("Weight exceeds a 10-bit slot")
    packed = sum(w << (10*i) for i, w in enumerate(weights))
    literal = hex(packed)
    if args.emit:
        print(literal)
    else:
        if f"({literal} >>> (10*r)) % 1024" not in LEAN.read_text(encoding="utf-8"):
            raise SystemExit("Generated weights differ from the Lean certificate")
        print(f"Matched {M} weights after {sweeps} sweeps, maximum {max(weights)}")


if __name__ == "__main__":
    main()
