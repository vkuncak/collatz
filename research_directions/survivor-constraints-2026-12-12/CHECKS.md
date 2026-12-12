# Reproduction and scope

Run in this directory using Python 3.10+ and a C++17 compiler. No network,
nonstandard libraries, large tables on disk or historical replays are required.

```sh
python3 check_centers.py
g++ -std=c++17 -O3 -Wall -Wextra -Werror check_anchors.cpp -o /tmp/collatz47-anchors
/tmp/collatz47-anchors
```

## Theorem 1

The finite checks are part of the [proof](EARLY.md). A depth or time
cap reached in either check raises an error. The bounds below were
observed on 12 December 2026.

* Depth-seven pairs (numerator, odd count) are
  `(-67,3) (-65,2) (-28,4) (-11,4) (1,3) (71,2) (224,2) (349,1) (689,1) (706,1) (2135,0)`.
* There are 86 depth-14 pairs and 16 short terminal tests.
  The 358 signed unit numerators reach a repeated state within 62 steps.
  The sole isolated terminal record is `(-173,16,0,-11)` in the order
  numerator, depth, weight, root. The periodic records are handled algebraically.
* The scan uses 64-bit unsigned arithmetic. Before each step the state
  is checked below 2^52 and time below 500. Powers of three are increased
  only from lower endpoints at most the current state. Both endpoint
  products thus stay below 2^55. Step totals are below 500 times the number
  of inputs. No floating-point values enter the proof.

| Anchor | Sources through anchor | Shortcut steps | Max first time to 1 | Max state | Hits including identity |
|---:|---:|---:|---:|---:|---:|
| 129140183 | 4782970 | 580904237 | 461 | 237318849425546 | 1 |
| 258280346 | 9565939 | 1208097167 | 481 | 1092571914585050 | 1 |

The rows are cumulative and overlap. In the original chat analysis the
same totals were also obtained by skipping even runs while checking
their intermediate states. The maintained driver checks every step.
Both were internal computations by the same researcher. There has been
no external peer review or formal verification. The frozen report,
its build and the historical Lean receipts are unchanged.

## Unrestricted arms

Run `python3 -B check_density.py` here after the two checks above. It uses
Python 3.10+ and a C++17 compiler named `c++`. It builds
[count_windows.cpp](count_windows.cpp) in a temporary directory.
The [late endpoint lemma](LATE.md) and the infinite continuation bound
are ordinary proofs. The following finite checks support [Theorem 3](DENSITY.md).

The script verifies all 27 integer identities, the signs and the exact
bounds for the geometric series. For r through 35 the signed forward
steps, root returns and all cycle increments use arbitrary precision.
At r from 36 through 40 the filter is relaxed. The signed C++ loop
has absolute starting value below 2^27, tests the state against 2^52
before every step, and uses at most 3^25 for the endpoint scale.
Its shift numerators are below 2^51. Negative odd inputs use exact
division of an even numerator. The total mass calculation uses rational
arithmetic throughout.

| r | Retained counts in order |
|---|---|
| 14–26 | all zero |
| 27–35 | 1, 3, 7, 13, 27, 65, 137, 265, 538 |
| 36–40 | 24593, 50489, 102851, 208731, 422038 |

The tail upper bound rounded up to millionths is 1554. For the two
units the finite ceilings are 7225 and 21506 millionths. Adding before
rounding gives 8778 and 23059 millionths respectively. Only the
weaker 0.009 and 0.024 bounds appear in the theorem.

In development an incorrect auxiliary test for an upper approximation
to log base 2 of 3 failed. The stated proof and passing check use
3^5 < 2^8. No rounding of logarithms enters the certificate.

## Aligned Mersenne ascents

Run `python3 -B check_gaps.py` for [Theorems 4 and 5](GAPS.md).
The output reproduces the 59-step and 173-step signed offsets and the
two-column first-equality table. The symbolic tree and a direct replay
on two positive lifts of all 262,144 residues agree on time and gap.
There are 91,890 certified classes and 170,254 classes left by the
depth-18 test. The progression with index 1 modulo 2^114 is separate.
All nine ternary lifts needed for the gap-7 transfer pass, including
the coefficient and size checks. Modular powering uses the fact that
2^n is a period of powers of 3 modulo 2^n. The valuation argument in
the proof supplies the quantifier over unbounded indices.

## Necessary conditions for one surviving orbit

Run `python3 -B check_product.py` for [Theorems 6 and 7](SHORTEST.md).
The finite reciprocal bound through shell 559, rounded up to millionths,
is 203873. The remaining analytic tail is at most 55/9216. Their sum
is below 21/100. The script checks the two base words of the gap-3
example. It does not verify convergence through the external height bound.
