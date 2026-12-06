# Cycle 9: a conditional closed-phase bound and the natural call rank

## Completed and verified

The new internal theorem proves the squared-input endpoint bound from
explicit closed-phase arithmetic data:

\[
\boxed{h,a>0,\quad n\ge2,\quad
n+1=2^h a,\quad 2y+1\le3^h a
\quad\Longrightarrow\quad y<n^2.}
\]

Every object in this statement is an internal finite ordinal in the
ambient set universe `V`. The statement is also exposed with the
requested stronger input guard `n>=3`. An exact first-even endpoint
identity and every further reduced endpoint are covered by separate
interfaces.

Two composition theorems turn these supplied identities into a setup
edge of the Cycle 8 `BoundedCallDependency` relation and strict decrease
of its explicit natural rank. This completes the arithmetic implication
from closed-phase data to the quantitative setup condition.

The package does **not** extract `h,a` from an actual maximal odd run or
derive the supplied endpoint identity from an implementation. It is a
conditional closed-phase bridge, not a complete formal maximal-phase
extractor or a refinement proof for the Python interpreter.

The full pinned replay passed with **15 new theorems**, all 15 public
roots included in the axiom and representation audit. There are no new
definitions. The only reported kernel axioms are `propext`,
`Classical.choice`, and `Quot.sound`, under the explicit ambient
`[ConLeche.SetTheory V]` hypothesis. All **120 recorded hashes** from
formal cycles 1–8 remain unchanged.

## 1. Exact internal interface

The principal theorem is `closedPhase_endpoint_lt_square` in
`CollatzPhaseSquareBound.lean`. Its hypotheses are:

- `Positive h` and `Positive a`;
- `n` belongs to the internal `omega` and `two` is a subset of `n`;
- `y` belongs to the internal `omega`;
- `vsucc n = ordinalMul (ordinalPower two h) a`;
- `vsucc (ordinalMul two y)` is a subset of
  `ordinalMul (ordinalPower three h) a`.

Its conclusion is `y` belongs to `ordinalMul n n`. Membership and
inclusion are the strict and non-strict comparisons between these
internal finite ordinals. `vsucc` expresses addition of one, avoiding
subtraction in both the input and output identities.

The endpoint `y` may be zero in this arithmetic theorem. Positivity is
required separately when constructing a typed drain call. No claim that
the integer factor `a` is odd, or that `h` is a maximal valuation, is
needed for the implication itself.

## 2. Proof of the squared-input bound

Put `P=2^h` and `Q=3^h`. Since `h>0`, strict increase of positive finite
powers in their base gives

\[
Q=3^h<4^h=(2^h)^2=P^2.
\]

This comparison is proved inside the same set universe, using the
previously checked finite-power comparison and internal identities
for a product square and a power square.

Because `a>=1`, we have `a<=a*a`. Multiplication by positive internal
finite ordinals and finite commutativity therefore give

\[
Qa<P^2a\le P^2a^2=(Pa)^2=(n+1)^2.
\]

The output hypothesis implies

\[
2y+1\le Qa<(n+1)^2.
\]

For `n>=2`, the inequality `2n<=n^2` yields

\[
(n+1)^2=n^2+2n+1\le2n^2+1.
\]

Combining these inequalities gives `2y+1<2n^2+1`. The new ordinal
successor comparison lemma cancels the two successors, and the earlier
finite multiplication comparison reflects `2y<2n^2` to `y<n^2`.

The proof is entirely finite arithmetic. It does not use a Collatz
termination hypothesis, a stopping-time bound, or an unbounded search.

## 3. Additional endpoint interfaces

`closedPhase_endpoint_lt_square_from_three` replaces `n>=2` by `n>=3`,
matching the usual positive odd phase input above one.

`closedPhase_endpoint_from_exact_identity` takes the equality

\[
2y+1=3^h a
\]

instead of the weak output inequality. This is the arithmetic form
expected immediately after the first even step following the specified
odd run, once the phase identity has been independently established.

`closedPhase_reduced_endpoint_lt_square` adds an internal finite
`z<=y` and proves `z<n^2`. Thus a verified sequence of further reductions
can preserve the squared-input bound without redoing the phase algebra.
The theorem supplies the monotonicity bridge; it does not itself
construct those reductions.

## 4. Composition with the Cycle 8 natural call rank

The separate Cycle 8 bounded relation permits a setup edge

\[
R(r+1,n)\longrightarrow D(r+1,n,y)
\]

when `n,y` are positive and `y<=n^2`. The new theorem
`closedPhase_setup_isBoundedCallDependency` proves exactly this edge
from the closed-phase hypotheses above and positivity of the endpoint.
The stricter conclusion `y<n^2` supplies the required weak bound.

`closedPhase_setup_rank_decreases` then applies the already audited
Cycle 8 ranking theorem. In ordinary finite arithmetic notation its
conclusion is

\[
y^{2^r}+2r
<n^{2^{r+1}}+2r+1.
\]

The formal statement uses the actual internal call constructors and
`boundedCallRank`. The hierarchy level `r` is an arbitrary internal
finite ordinal. The original input is retained as the anchor.

This composition proves that **the displayed arithmetic phase data are
sufficient for a strictly decreasing natural setup rank**. To apply it
to a concrete maximal-phase routine, the remaining task is to derive
the input factorization and output identity from that routine's actual
guarded execution.

## 5. What remains outside this package

The following are not formalized by this new module:

1. An internal valuation or maximal-odd-run algorithm producing `h,a`.
2. Derivation of the supplied closed-phase identities from an actual
   finite Collatz phase, including its maximal even suffix.
3. A refinement of concrete Python call transitions to the internal
   bounded dependency relation.
4. The new two-burst grammar, its complete parser, or the
   `14*bit_length(n)` structural budget.
5. Universal selector coverage or universal Collatz termination.

The two-burst completeness argument is reviewed separately. It is not
an axiom, premise, or consequence hidden in these formal theorems.

## 6. Verification and reproduction

The upstream repository is <https://github.com/vkuncak/jech-formal>,
pinned to `d1e620e5f5ba43c73579f1689542a2fde6886944`. The replay uses Lean
4.36.0 with no Mathlib, no new axioms, no omitted proofs, and warnings
as errors. Twelve earlier modules are rebuilt into `formal_cycle9`,
followed by the new source and its complete audit module.

Run from the project parent:

```sh
bash collatz_ordinal/formal_cycle9/build.sh
```

`CollatzCycle9Audit.lean` prints the axioms and audits the representations
of all 15 public theorems. The excluded representations are `Nat`,
`Int`, `Rat`, `List`, `Fin`, `Quotient`, and
`ConLeche.SetTheory.vnat`, subject to the upstream auditor's documented
bootstrap cuts. This supports the internal representation discipline;
it is not a separate consistency or conservativity theorem for the
foundations.

The new verification receipt records 19 source/build/audit hashes and
12 earlier source hashes. It verifies every hash recorded by all eight
earlier formal receipts, totaling 120 preserved hashes. Earlier source,
logs, and receipts are unchanged.

`deliverable_files.json` lists the source, audit, reproducible scripts,
report, receipt, version records, and all build logs. Generated `.olean`
objects, the toolchain, and the upstream checkout are excluded.
