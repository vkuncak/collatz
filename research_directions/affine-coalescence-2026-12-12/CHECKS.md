# Reproduction and verification scope

Use Python 3.10 or later and a C++17 compiler under the names below.
Run from this directory in a checkout containing the component from
[PR #47](../survivor-constraints-2026-12-12/CHECKS.md).

```sh
python3 -B check_pairs.py
python3 -B check_mersenne.py
python3 -B check_delays.py
g++ -std=c++17 -O3 -Wall -Wextra -Werror ../survivor-constraints-2026-12-12/check_anchors.cpp -o /tmp/collatz48-anchors
/tmp/collatz48-anchors
```

## Affine pairs and their applications

Theorems A–E are written mathematical arguments. Theorem E uses
Schlickewei's Subspace Theorem. The code does not compute its
exceptional lines or a starting threshold. No finite sample is
used to prove a density limit.

[check_pairs.py](check_pairs.py) compares the sorted exponent and
intercept transitions with direct iteration on two positive lifts
of every residue modulo $2^{15}$. The numbers of identity classes are

| $d$ | $b$ | Count out of 32,768 |
|---:|---:|---:|
| 0 | 1 | 12450 |
| 0 | -2 | 8111 |
| 1 | 2 | 17685 |
| 1 | 1 | 17917 |
| 1 | -5 | 2523 |
| 2 | 2 | 3260 |

The script also checks small instances of the decreasing tied-gap
rule and valuations of power differences. For [Theorems G and H](BRIDGE.md)
it checks the tracking formulas, all specified parities and the two
branches on 1,024 starts, including the exact two first-hit pairs
$(645,588)$ and $(668,351)$ in the text. It checks the $k=2$ example
in [Theorem I](GLOBAL.md). These are examples and algebra checks.

## Computer-assisted portions of Theorem F

[check_delays.py](check_delays.py) uses exact integers and fractions.
It imports the [old residue weights and large-window driver](../survivor-constraints-2026-12-12/check_density.py)
which invokes `c++` in a temporary directory. The
[original bounds on integer sizes](../survivor-constraints-2026-12-12/CHECKS.md)
apply to the unchanged C++ operations. Running with Python checks
disabled is rejected.

* Depths seven and fourteen give 16 and 304 pairs respectively.
  There are 38 short terminal tests. The terminal records
  (center, first depth, weight, repeat period or zero) are
  `(-173,16,0,0)` and `(-65,7,0,6)`.
* The signed cut windows for $r=14,\ldots,26$ give zero candidates.
  The counts for 27 through 35 are 1, 3, 7, 13, 27, 65, 137, 265,
  538. For 36 through 40 the relaxed counts are 24593, 50489,
  102851, 208731 and 422038.
* The finite and total ceilings in millionths are respectively
  7225 and 8778 for unit 1, 21506 and 23059 for unit 2.
* The anchor scan through 9,565,939 starts takes 1,208,097,167
  shortcut steps in total. The largest state is 1092571914585050.
  Each anchor interval family has one hit, its identity.

The arbitrary number of additional odd letters is handled in the
[proof](DELAYS.md) before the finite recurrences. No cap on that
number is imposed in the proof or tested by extrapolation.

## Pointwise restrictions and the simultaneous gap test

[Theorems J and K](POINTWISE.md) use the rational Subspace Theorem.
[Theorem L](ALL_GAPS.md) uses a finite table of all 40 possible gaps
on the 59-bit cylinder and integer inequalities, with a separate
asymptotic extension using the Subspace Theorem. The
[checker](check_mersenne.py) recovers the ten rows before grouping,
the delay class 225921 modulo 262144, and the three initial states
for the sharpness argument. An early draft of the test expected the
same intercept on both six-bit classes. Direct iteration gives -2
and -1 respectively, as recorded in the proof.

These checks are internal. There has been no external review or formal
verification of this supplement. The earlier guide and report have
not been rebuilt or modified.
