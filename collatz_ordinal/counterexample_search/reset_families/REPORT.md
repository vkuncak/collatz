# Exact exploration of the reset residual

Date: 6 December 2026. All calculations here are new exploratory work;
the completed cycle-12 implementation and its receipts are unchanged.

## Outcome

The search considered 901 distinct structured inputs, 900 exceeding `2^71`.
Every one has a verified first descent. No unexpected cycle or unresolved
finite-budget survivor remains in this sample. These are selected patterned
inputs, not an exhaustive interval or a uniform theorem for the family.

The family from the report is

\[
 n_j=(2^{6j+2}-13)/9,\qquad j\equiv6\pmod{32}.
\]

The initial sweep used all 256 parameters `j=6+32k`, `0<=k<256`, selected
larger `j=2^k+6` through `k=17`, and 640 related inputs

\[
 n_{j,u}=\bigl(2^{6j+2}(36u+1)-13\bigr)/9,
 \quad j\in\{38,70,102,262,1030\},\quad1\le u\le128.
\]

Duplicate parameter pairs were removed. `results.jsonl` preserves the first
run, including a 25-second timeout for the largest input. The later exact
records in `long_confirmations.json` resolve that timeout. `summary.json`
reports the resolved status, rather than counting the stale timeout as a
candidate. The exact first-descent searches cover 34,203,912 shortcut steps
in total, represented by maximal-phase acceleration.

### Two long patterned inputs, both reaching one

| Parameter | Input bits | Decimal digits | First-descent shortcut steps | Shortcut steps to one | Ordinary steps to one |
|---|---:|---:|---:|---:|---:|
| `j=65542` | 393,251 | 118,381 | 1,503,225 | 3,400,378 | 5,297,664 |
| `j=131078` | 786,467 | 236,751 | 3,012,009 | 6,821,803 | 10,629,676 |

The larger input reaches a maximum bit length of 1,246,523 before returning
to one. Its shortcut orbit uses 3,807,873 odd steps. The smaller uses
1,897,286 odd steps and reaches 623,290 bits. Ordinary-map step counts are
shortcut steps plus odd steps. The two full-convergence results agree
exactly with the independently implemented polynomial binary-splitting
engine in `../macro/large_patterns.cpp`, including the odd-step totals.

The exact first-descent endpoints are preserved in
`endpoint_65542_first.hex` and `endpoint_131078_first.hex`. They are below
the original inputs but are not themselves one. The files ending in
`_converge.hex` contain one. Separate elementary replays, documented in
`elementary_confirmations.json`, check one shortcut step at a time and
compare first-descent endpoint files byte for byte. The initial sweep also
contains 25 Python elementary replays for smaller cases.

## Algebraic simplification: these resets become Mersenne inputs

The binary spelling of the original reset input is exactly

\[
 n_j=\bigl((111000)^{j-1}11011\bigr)_2.
\]

The initial actual phase is `P_2=110`, and

\[
 C^3(n_j)=\frac{9n_j+5}{8}=2^{6j-1}-1.
\]

Thus convergence of this reset family is exactly equivalent, input by
input, to convergence of the Mersenne subsequence with exponent `6j-1`.
It is not a uniform proof of either family. For the generalized inputs,
the same computation gives

\[
 C^3(n_{j,u})=(36u+1)2^{6j-1}-1.
\]

This reduction explains why the long patterned starts force an enormous
odd run: the next maximal odd run has length exactly `6j-1`.
At shortcut time `6j+2` the original input has reached

\[
 M_j=3^{6j-1}-1.
\]

Every shortcut step reduces a positive integer by at most a factor two.
Therefore any first-descent time has the rigorous lower bound

\[
 \tau(n_j)\ge6j+2+
 \operatorname{bitlength}\!\left(\left\lfloor M_j/n_j\right\rfloor\right).
\]

Long initial excursions in these digit strings are forced by construction;
their mere presence is not evidence of nontermination.

## A further obstruction to the proposed repeated-connector grammar

This is an ordinary paper proof, not a new Lean theorem or a claim about
the public selector. It applies to the proposed grammar in
`NEXT_CYCLE13_NOTES.md`, where an expanding phase `P_a=1^a0` must end odd
before a tail or a following expanding phase can start.

For `j=6 (mod 32)`, the previously proved initial word is

\[
 P_2P_{6j-1}T_1\,0\,T_1\,0,
\]

after which the odd checkpoint is

\[
 Z=\frac{3^{6j+1}+13}{128}>n_j.
\]

Now restrict to the infinite subfamily `j=38 (mod 512)`. The exact modular
identities

\[
 3^{229}\equiv2419\pmod{4096},\qquad
 3^{3072}\equiv1\pmod{4096}
\]

give `Z=19 (mod 32)`. Hence `v_2(Z+1)=2` and
`v_2((9Z+5)/4)=2`: the next actual maximal phase is exactly `1100`.
After its first even bit the input is still even. Consequently no tail or
next expanding phase may begin at that location in the proposed grammar.
This obstruction persists for every supplied tail cap; allowing arbitrarily
many connectors *after tails* does not admit this intervening zero.

The endpoint after this `1100` phase is

\[
 \frac{9Z+5}{16}
 =\frac{3^{6j+3}+757}{2048}>n_j.
\]

For the final inequality, `9*3^(6j+3)>2^(6j+13)` already holds at `j=2`
and propagates because `3^6>2^6`. The positive numerator correction
strengthens it. Thus this extra contracting phase still does not close
the retained original target in the subfamily.

The finite morphology sweep found this same type of obstruction in all
256 dense residual samples, after between two and twelve tails. These
finite observations are broader than the proved congruence subfamily;
they are not promoted to a theorem for all `j=6 (mod 32)`.

This is an infinite **raw grammar obstruction**. Existing direct families
or recursive fallback may accept the same starts. In particular, it is not
an infinite public-selector failure result, and the computations above
show first descent for every sampled member.

## Algorithms and reproduction

`reset_search.c` uses GMP integers and the exact maximal-phase identity

\[
 h=v_2(x+1),\quad a=(x+1)/2^h,\quad y=3^ha-1,
 \quad e=v_2(y).
\]

The odd run increases, so a first crossing can occur only in the even
run. If `y/2^e` is below the target, the code clips to the least crossing
using `bitlength(floor(y/target))`. Otherwise it records the full phase.
All trajectory operations are exact; wall-clock arithmetic controls only
the explicit time budget. Brent cycle detection operates on phase
endpoints. A cycle status would require independent confirmation; none
was observed. The full-convergence mode changes the crossing threshold
to two, so its successful endpoint is exactly one.

From the repository root:

```sh
python collatz_ordinal/counterexample_search/reset_families/run_search.py --dense 256 --max-power 17 --core-count 128 --seconds 25 --phases 10000000
python collatz_ordinal/counterexample_search/reset_families/analyze_morphology.py
python collatz_ordinal/counterexample_search/reset_families/summarize.py
```

The C program accepts `j u max_seconds max_phases [endpoint_hex_file|-]
[converge]`. The long confirmations use a 160-second cap; the largest
first-descent computation completed in about 29 seconds and its full
convergence in about 47 seconds in this environment. The separate
`verify_elementary.c` takes `j u expected_steps expected_odds expected_peak
endpoint_hex_file` and executes the actual shortcut recurrence directly.

These searches do not prove convergence of all integers, establish a new
contiguous empirical lower bound, or exclude a smaller nonterminating
trajectory merely from an isolated first descent.
