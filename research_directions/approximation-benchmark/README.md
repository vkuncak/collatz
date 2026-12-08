# Shared exact benchmark for approximation and interior carry arithmetic

This is the first finite work package of the plan in report Section 30.10.
It starts from `main` at `e052e090202fe574bff31b10838dfa46971a454c`, after
PR #20. The benchmark is shared by the approximation-height and interior-block
branches; it makes no uniform Collatz or residual-descent claim.

Run from the repository root:

```sh
python3 research_directions/approximation-benchmark/build_benchmark.py
```

The driver writes [benchmark_records.json](benchmark_records.json) and
[benchmark_receipt.json](benchmark_receipt.json). It currently verifies
5,599 overlapping exact assertions, producing 79 prefix records, six
predeclared interior cells, and ten labelled phase controls. All decision
arithmetic uses integers and reduced fractions. Large cofactors are recorded
exactly but are not asserted to have a computed prime factorization.

## One source, with its original target retained

An odd word has valuations `a_1,...,a_n`, total `S_n`, and affine numerator

\[
B_n=\sum_{i=0}^{n-1}3^{n-1-i}2^{S_i},\qquad
2^{S_n}y_n=3^n z+B_n.
\]

Each record contains the source `z`, original descent target `N`, word,
endpoint, full odd-source modulus `2^(S_n+1)`, and its exact source residue.
The terminal oddness bit is included. For a residual checkpoint, the tree
and address fields refer to `z`, not `N`; `N` remains the descent target.
The canonical prefix from `N` to `z` is independently replayed and checked.

The tree fields use the least compatible index from report Section 5.5.
The same completion is calculated both after the terminal odd shortcut
step (anchor 2 or 4) and at the odd checkpoint (anchor 1 or 7/3). Its
reduced numerator, denominator, height, and actual precision are retained.
For a formal word these are formal completions: no claim that the supplied
source has that parity word is inferred from the formula.

The fixed positive-center dictionary is `{1,5,7,5/3}`. For each center,
the source completion is

\[
\widehat z_n(c)=-\frac{B_n+c2^{S_n}}{3^n},\qquad
z-\widehat z_n(c)=\frac{2^{S_n}}{3^n}(y_n+c).
\]

We retain reduced heights, exact error, shifted valuations, the cofactor
away from 2 and 3, and adjacent reduced cross-determinants. The transition
pairs are all four constant centers and `1->5`, `5->7`, `7->5`.
The determinant is checked both from reduced fractions and from the
cleared phase-defect formula. These agreements are consistency checks,
not independent arithmetic exclusions.

## Reconstruction: certified minima or explicit bounds

Source reconstruction and reconstruction of the known prefix of `Q(z)`
occupy different fields. Given residue `r mod 2^k`, the strict symmetric
budget is

\[
H_0=\left\lfloor\sqrt{(2^k-1)/2}\right\rfloor.
\]

Extended Euclid seeks the unique reduced odd-denominator rational of
height at most `H_0`. If found, its height is the actual minimum: any
smaller candidate would also lie inside the uniqueness window. If absent,
the record states the lower bound `H_0+1` and an explicit congruent
upper witness. It does not call that witness optimal. At small precisions
the result is also checked by exhaustive primitive numerator/denominator
pairs. The separate independent review uses the continued-fraction
criterion, rather than importing this implementation.

A finite denominator-three witness is only a rational matching the known
prefix. The field `infinite_address_identified` remains false. No sampled
height is substituted for the all-precision hypothesis of the stability
criterion in report Section 9.2.

## Controls and observed boundaries

| Control | What the record checks |
| --- | --- |
| Sources 3, 5, 7, 27 | Actual finite paths, tree orientation, reduced completions, and first hits |
| Actual residual `r=4`, cuts 16,18,19,31,32 | Same source, exact carry headroom, fixed-suffix and suffix-free certificates |
| Formal J71 word, cuts 16,17,18,19,346 | First invalid odd checkpoint 17 and precision frozen at 52 source bits |
| Actual `r=5`, cuts 660 and 661 | Genuine survivor at total 1327, full precision 1328; subsequent descent kept separate |
| `(1,2)` shadows, parameters 1,2,4,8 | One completed rational across a long zero-defect run |
| Resonant resets, parameters 0,1,2,4,8 | Two completed rationals, one nonzero phase event, source-dependent precision gain |
| Positive cycle at 1, sixteen transitions | Seventeen chronological completions but only one distinct labelled state edge |

The J71 endpoint is excluded by the fixed nine-step-suffix upper bound
at prefix 19, but not 18; with no suffix fixed, at prefix 32, but not 31.
The full odd-source precisions are respectively 56 and 83 bits.
The formal word still matches only 52 bits at its final claimed
precision 640. It therefore receives no actual-address reconstruction
record beyond its failed guard.

The reset control is

\[
z_h=(2^{6h+5}-11)/3.
\]

Its canonical labels `1,5,7,5,7,...` give just `R=1` and `R=11/3`;
their primitive determinant is 8. The source precision at the second
completion is `6h+5`. All displayed pre-exit states retain the original
target. The corresponding approximation note proves this for every
parameter; the sample is a control of the implementation.

## Interior cells selected before approximation scores

For each `r=4,5`, fix `p=16`, suffix depth `k=9`, horizon
`n=floor(17L/8)`, and critical total `s=U_n`. Using the proved bulk interval,
take its central third and list the odd endpoints not divisible by 3.
Select the first, lower median, and last. This rule does not consult
reconstruction heights or phase scores.

| Residual parameter | Horizon | Critical total | Eligible central endpoints | Selected carry indices |
| --- | ---: | ---: | ---: | --- |
| 4 | 346 | 639 | 12 | 19,26,35 |
| 5 | 1034 | 1919 | 46 | 70,103,137 |

The carry index is relative to the existing odd linear baseline `Y_*`.
Every cell record includes its full integer endpoint, an exact bounded
reverse suffix, its required middle numerator, and its strict middle
interval bounds. These are retained formal cells. They do not certify an
actual word joining the specified source to that endpoint.

The interior-block continuation measures what additional source precision
excludes these cells and proves a separate same-cell modular obstruction.
It uses these predeclared cells without changing their selection rule.

## Provenance and scope

The only formal-word input is the frozen RLE witness in
`residual-parameter-cylinders/receipt.json`; its SHA-256 is checked before
use. The archived J71 endpoint/suffix file supplies the comparison target,
which is independently replayed. The current driver does not run the old
research suites or Lean proofs. The source hashes and exact scope of the
ordinary independent review accompany this component.

The benchmark establishes consistency of the finite common coordinates.
It supplies neither a new best-approximation theorem nor a uniform bound
on address height, carry membership, stopping time, or original-target
descent.
