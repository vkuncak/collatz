# Cumulative parity constraints and nonperiodic exclusions

This continuation starts from `b1412ee05e4b3199c421bb469f24bd1335dcdeaf`
on the unmerged `research/arithmetic-reductions` branch. It addresses
the remaining actual-tail condition for

\[
L_r=2\cdot3^r+1,\quad N_r=2^{L_r}-1,\quad
H_r=(3^{L_r+2}+c_r)/64.
\]

The actual tail odd count is `A_r(q)`; define its positive odd excess
by `E_r^+(q)=max(2A_r(q)-q,0)`. The previously proved sufficient
condition `A_r(4L_r)<=floor(17L_r/8)` implies actual descent by
`5L_r+6`. That condition is still unproved for unbounded `r`.

## Established results

| Component | Result | Exact scope |
|---|---|---|
| [Rational approximants](approximants/RESULTS.md) | Explicit Padé approximants prove irrationality of the 2-adic seeds of a specified Thue–Morse paired-block class. | The blocks must satisfy the stated noncommuting-offset and multiplier/precision inequalities. No generic automatic-word claim is made. |
| [Finite agreement bound](approximants/RESULTS.md) | The residual checkpoint cannot follow the expanding code `0→110,1→1110` for as many as `21L_r+45` bits. | A mismatch is proved; it does not imply descent. |
| [Cumulative arithmetic](arithmetic/RESULTS.md) | Late repetitions obey a prefix-dependent Yu bound; a short repeated-block description forces a crossing and actual descent beyond an explicit cutoff. | The description is a sufficient hypothesis, not a proved property of every actual tail. |
| [Actual complexity](arithmetic/RESULTS.md) | The number of constant parity runs in the first `3^r−3` actual tail bits grows at least on the scale `r/log r`. | Unconditional for the residual family; much weaker than an odd-density bound. |
| [Symbolic obstruction](symbolic/SYMBOLIC.md) | An explicit aperiodic word is expanding at every prefix, fourth-power-free, and has linear factor complexity. | Shows that local repetition restrictions alone do not force balance; its irrational seed excludes it as an integer counterexample. |
| [Uniform bounded-prefix certificate](search/RESULTS.md) | `(E_r^+(q))^2<=2rq` for every `r>=1` and every `1<=q<=8192`. | Exact finite scan for `r<=4095`, elementary inequality for all larger indices. It does not cover the growing `4L_r` endpoint uniformly. |

The stored actual traces also satisfy the proposed excess bound at
every prefix through `4L_r` for `r=1,...,12`. The exact witness
`r=7,q=164,A=102` falsifies three stronger proposed estimates.

The direct late-run method has a proved limitation: for an all-odd
run after `q` steps, its rational logarithmic target has height
greater than `(q+6)log 2`. The height cannot be reset to a quantity
depending only on `r` in that representation.

## The remaining statement

A sufficient next theorem is

\[
\boxed{(E_r^+(4L_r))^2\le8rL_r\qquad(r\ge6).}
\]

It gives `E_r^+(4L_r)<=L_r/4` because `L_r>=128r`; the five
smaller indices already have exact descents. The new Padé argument
provides a concrete method for ruling out some nonperiodic bad
patterns. Extending it requires controlled rational approximants
for a justified larger class, together with a proof that the class
captures the actual obstruction. Neither that coverage nor the
displayed endpoint bound is established here.

## Reproduction

From the repository root, use Python 3 with exact integer arithmetic:

```sh
python3 collatz_ordinal/parity_gap/arithmetic/verify_arithmetic.py
python3 collatz_ordinal/parity_gap/symbolic/verify_symbolic.py
python3 collatz_ordinal/parity_gap/approximants/verify_approximants.py
python3 collatz_ordinal/parity_gap/search/search.py --output collatz_ordinal/parity_gap/search/receipt.json
python3 collatz_ordinal/parity_gap/search/verify_controls.py
```

The complete search audits 33,546,240 modular parity bits plus the
6,377,328 bits of the twelve stored long tails. These scopes overlap;
the counts are not a count of distinct trajectories or a contiguous
Collatz verification bound. The exact guard, symbolic, and Padé
controls have separate receipts. The infinite conclusions rest on
the included mathematical proofs and the stated published input,
not on extrapolation of these finite checks.

`proof_review.json` records independent ordinary-proof reviews.
`artifact_manifest.json` fixes the new files and their older dependencies.
No older research source is modified, no new Lean declaration is
added, and no historical Lean replay is claimed.
