# Cycle 4: internal parity evaluation and fixed-target recursive dependencies

## Completed results

This cycle closes two specific formalization gaps.

First, the development now constructs an **internal finite parity-word
evaluator** and proves its exact equation for the actual shortcut Collatz
iterates. The affine identity is derived from every prescribed parity
guard. It is no longer an unproved premise of the new word-level descent
theorem.

Second, the development proves that **recursive transfer calls ordered by
the current internal natural are well-founded**, while retaining the
original comparison target. For a sound total partial-selector graph, its
closure reaches either an endpoint below the original target or an explicit
selector gap. The gap alternative remains in the conclusion.

Both mathematical modules have been compiled and audited at the pinned
Jech revision. These results do not establish residue guard correctness,
absence of gaps, full executable-checker correctness, or Collatz termination.

## 1. Internal parity-word evaluator

All natural numbers, word lengths, indices, coefficients, sequence graphs,
and ordered-pair states are objects of the ambient internal set universe
`V`. Natural-number membership means membership in its `omega`.

A word of internal length k is a function graph

\[
w:k\longrightarrow 2.
\]

Its zero value prescribes an even step, and its one value prescribes an
odd step. The coefficient state lies in the internal product
`prod omega omega`. Starting with

\[
A_0=1,\qquad b_0=0,
\]

the finite evaluator applies

\[
(A_{i+1},b_{i+1})=
\begin{cases}
(A_i,b_i),&w(i)=0,\\[2mm]
(3A_i,\;3b_i+2^i),&w(i)=1.
\end{cases}
\]

`wordAffineHistory_isFunctionFrom` proves that the complete coefficient
history is a function graph from k+1 into omega x omega. This is a total
finite-recursion construction. It uses the supplied length and word; it
does not search for a descending Collatz iterate or a hit of one.

The evaluator is implemented with the upstream internal
`finiteRecursionGraph`. The state is a set-coded ordered pair, rather than
a host-language list of external natural numbers. The multiplier and
offset functions are projections of this internal history.

### Exact guard and actual-iterate identity

`GuardedParityWord w k n` requires both the graph typing above and the
following condition at **every** internal index i<k:

\[
w(i)=0\quad\Longleftrightarrow\quad C^i(n)\text{ is even}.
\]

Here C is the already formalized shortcut map, including its existing
internal arithmetic definition. The guard is a statement about the actual
iterates, rather than an assumed identity for an affine surrogate.

`parity_word_affine_prefix` proves, for every j<=k,

\[
\boxed{2^j C^j(n)=A_j n+b_j.}
\]

`parity_word_affine_equation` gives the full-length specialization

\[
\boxed{2^k C^k(n)=A_k n+b_k.}
\]

The proof uses internal natural induction. In the even branch, the
previously checked shortcut definition gives 2*C(x)=x. In the odd branch,
the new `shortcut_odd_affine_equation` derives 2*C(x)=3*x+1 from that
definition. The cycle-3 affine composition theorem then gives precisely
the two coefficient updates above. Every coefficient and intermediate
iterate is proved to be an internal natural; positivity of iterates comes
from the earlier checked dynamics.

### Every fixed finite prefix has such a word

`actualParityWord n k` is the bounded internal graph whose value at i is
zero when C^i(n) is even and one otherwise.
`actualParityWord_isFunctionFrom` and `actualParityWord_guarded` prove its
typing and every required parity condition. Thus
`actual_parity_affine_equation` gives the exact affine formula for any
prescribed finite prefix without separately assuming a matching word.

This construction is independent of a termination search: k is supplied
in advance. It does not produce a k at which the orbit descends. These are
classical, noncomputable internal graph definitions. Their totality is a
set-theoretic theorem; this cycle does not claim verified code extraction.

## 2. Word-level class descent

The new theorem `guarded_parity_word_class_descent` combines the proved
word equation with the previous endpoint theorem. Its exact obligations
are:

- k is a nonzero internal natural;
- w is an internal word of length k into two;
- m is an internal natural lower bound for every positive eligible n;
- every eligible n matches every prescribed parity guard in w;
- the strict endpoint test holds at that lower bound:

\[
A_k m+b_k<2^k m.
\]

The conclusion is, for every positive eligible n, a positive finite
descent witness. In fact the proof uses the prescribed k itself:

\[
C^k(n)<n.
\]

The strict endpoint theorem still checks descent against the original n.
The representative m need only be a proven lower bound; leastness is
stronger than this arithmetic theorem requires.

This removes the cycle-3 obligation to assume the general word's exact
affine iterate identity. It does **not** remove the need to prove that
symbolic dyadic residue or valuation guards imply all the semantic parity
guards. Nor does it construct the least eligible representative from an
encoded residue condition. The fixed word may be interpreted uniformly
on a class only after those obligations have been established.

## 3. Independent recursive dependencies with a fixed anchor

Let N be the original comparison target. Define its active checkpoint
carrier by

\[
K_N=\{y\in\omega:y>0\ \text{and}\ N\le y\}.
\]

An `AnchoredDependency H N z y` has z,y in this carrier, z<y, and finite
actual reachability from y to z under H. The target N does not change
when the current checkpoint changes from y to z.

`anchored_dependency_wellFounded` proves that this call relation is
well-founded. Its proof is independent of Collatz dynamics: it follows
from strict descent of the current natural. More generally,
`natural_dependency_wellFounded` handles any relation on any internal
subcarrier of omega that strictly decreases its current element.

The permitted initial phase N→y may end above N. That growth does not
invalidate the recursive call measure: subsequent calls must decrease y,
and the original N remains the success threshold.

### Total partial-selector interface

A selector is an internal total function graph

\[
D:\omega_{>0}\longrightarrow\omega,
\]

where D(y)=0 means an explicit gap. For every nonzero return, the soundness
premise supplies

\[
0<D(y)<y,
\qquad y\longrightarrow_H^* D(y).
\]

The positivity of a nonzero return follows from the selector's codomain.
The reachability witness is finite. The theorem does not assume a uniform
bound on the number of arithmetic steps in one selected certificate.

`total_partial_selector_closure` proves that, from every positive current
checkpoint y, the following disjunction holds:

\[
\begin{aligned}
&\exists z>0:\quad z<N\ \land\ y\longrightarrow_H^*z,\\
\text{or}\quad
&\exists g>0:\quad N\le g\ \land\ D(g)=0\ \land\ y\longrightarrow_H^*g.
\end{aligned}
\]

The theorem does not assert uniqueness of the endpoint. Its proof
performs internal well-founded induction on the current natural and
concatenates finite reachability witnesses.

This is a termination argument for the recursive dependency structure,
with failure represented by a gap. The supplied graph's totality and
certificate soundness remain explicit hypotheses. To apply the theorem
without circularity, they must be established independently; defining a
selector by an unproved search for a descending Collatz iterate would
not discharge those hypotheses. A fixed bounded partial selector that
returns zero when no certificate is found is the intended application.

### Original-target result after any finite initial phase

`original_target_or_gap` assumes a positive original anchor N, a positive
checkpoint y, and a finite actual phase N→y. Under the selector hypotheses
above, it proves

\[
\boxed{
\begin{aligned}
&\exists k\in\omega\setminus\{0\}:\quad H^k(N)<N,\\
\text{or}\quad
&\exists g>0:\quad N\le g\ \land\ D(g)=0\ \land\ N\longrightarrow_H^*g.
\end{aligned}}
\]

The proof composes the initial phase with every finite recursive transfer.
If the endpoint lies below N, its total time cannot be zero, because N
is not a member of itself. Thus the result is a genuine positive-time
descent below the **original** target. A mere decrease below an inflated
intermediate value is not accepted as final success.

For the actual shortcut map, the earlier dynamics modules supply the
needed positivity facts for the initial phase. For N>1, a hit of one is
already below the target. This theorem is a first-descent-or-gap result;
it does not assert that gaps are absent or that every start reaches one.

The result applies to one fixed supplied selector. A hierarchy with a
separate decreasing selector tier would require an additional order on
that tier. No such hierarchy is silently included in this theorem.

## 4. Verification evidence

The full replay script completed with exit code zero.

| Check | Result |
|---|---|
| Pinned Jech commit | `d1e620e5f5ba43c73579f1689542a2fde6886944` |
| Toolchain | Lean 4.36.0 and matching Lake |
| Normal upstream `lake build` | Passed |
| Prior dependencies rebuilt locally | Five modules |
| New mathematical modules | Both passed with warnings treated as errors |
| Public declarations axiom-audited | 42: 30 theorems and 12 definitions |
| Representation audit | 20 principal roots passed |
| Reported kernel axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Prior recorded source/log hashes | All 36 preserved |

The representation audit excludes `Nat`, `Int`, `Rat`, `List`, `Fin`,
`Quotient`, and `ConLeche.SetTheory.vnat`, while retaining the upstream
auditor's documented bootstrap boundaries. No mathlib, new mathematical
axiom, proof placeholder, or host-natural representation has been added.
The explicit `[ConLeche.SetTheory V]` hypothesis and inherited universe
and Infinity bootstrap remain in force. This is dependency evidence,
not a first-order conservativity result.

All five prior dependencies were rebuilt into this new cycle's output
directory. Earlier sources, compiled modules, logs, and receipts were
preserved. The new receipt rechecks every hash recorded in the three prior
verification receipts and records those receipts' hashes as well.

| File | Purpose |
|---|---|
| `CollatzParityEvaluator.lean` | Internal finite word evaluation, actual parity realization, exact iterate equation, class descent |
| `CollatzRecursiveDependencies.lean` | Current-natural well-foundedness and fixed-target descent-or-gap closure |
| `CollatzCycle4Audit.lean` | Every public declaration's axioms and 20 representation roots |
| `build.sh`, `receipt.py` | Complete replay and evidence checks |
| `verification_receipt.json` | Versions, exact scope, source/log hashes, and prior-artifact preservation |
| Build and audit logs | Executed verification evidence |

Replay from a directory alongside the prior `formal` and `formal_cycle3`
directories:

```bash
bash build.sh /absolute/path/to/jech-formal /absolute/path/to/lake /absolute/path/to/collatz_ordinal
```

Compiled objects and the upstream checkout/toolchain are deliberately not
part of the deliverable manifest; the sources and replay evidence are.

## Remaining formalization boundary

The completed bridge is now:

\[
\text{all finite semantic parity guards}
\Longrightarrow
\text{exact affine iterate equation}
\Longrightarrow
\text{strict original-target descent},
\]

with an independently checked partial-selector closure that preserves a
gap outcome. The remaining obligations are:

1. Prove that the proposed symbolic residue and valuation guards imply
   every required semantic parity guard, including composed blocks.
2. Construct and specify the least eligible representative internally.
3. Encode complete certificate records and their acceptance predicate,
   and connect them to the executable checker and selector.
4. Establish the selected internal graph's totality and nonzero-output
   soundness from that concrete implementation.
5. Prove any claimed absence of gaps or universal certificate coverage.

No theorem in this cycle proves universal Collatz termination. The
recursive-call order used here is ranked by the current natural, so a
target beyond omega is not needed for this interface. This does not bound
the ordinal complexity of every possible future certificate language or
settle the proof-theoretic strength of the conjecture.
