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
