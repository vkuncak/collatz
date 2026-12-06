# Checked internal Collatz dynamics

## Result and scope

The first formalization experiment is complete on the **internal positive
integers of the Jech companion's set universe**. Three new Lean modules
construct the ordinary and shortcut Collatz dynamics, establish their common
basin of one, and prove the first-descent and stopped-well-foundedness
equivalences. A fourth file audits the results. The development uses the
project's existing set-valued ordinal arithmetic and internal iteration
graphs. It does not import mathlib, add an axiom, use `sorry`, or replace
the internal positive carrier or iteration indices with Lean's `Nat`.

The formalized implications **do not establish the premise of universal
first descent or universal termination**. Exact ordinal ranks on the basin
and the expanded multiset system remain outside this formalization.

### Verified environment

- Upstream: <https://github.com/vkuncak/jech-formal>.
- Pinned revision: `d1e620e5f5ba43c73579f1689542a2fde6886944`.
- Lean: 4.36.0, the version specified by that revision.
- The repository's ordinary `lake build` completed successfully, including
  its existing audit targets; the initial uncached build had 1,768 jobs.
- All three new modules compiled with `autoImplicit=false` and
  `warningAsError=true` through `lake env lean`.
- All **92 public definitions and theorems** were checked with `#print axioms`.
- The repository's `#audit_set_representations` passed for **15 main roots**,
  excluding `Nat`, `Int`, `Rat`, `List`, `Fin`, `Quotient`, and
  `ConLeche.SetTheory.vnat`, with the auditor's documented upstream bootstrap
  boundaries.
- The only kernel axioms reported were `propext`, `Classical.choice`, and
  `Quot.sound`.

These are proof-dependency results, not a claim that the set universe exists
in a weaker foundation. Every theorem retains the explicit hypothesis
`[ConLeche.SetTheory V]`. The inherited universe and Infinity bootstrap
assumptions of the pinned project remain in force; the representation audit
uses the same documented cuts as the project's own auditor.

## Mathematical statements

Write `one = succ(empty)` and

\[
\operatorname{Positive}(n)\iff n\in\omega\ \land\ n\ne\varnothing.
\]

For a set-valued map \(H\), `iterate H n k` evaluates Jech's internally
constructed graph `omegaIteration H n` at the internal natural index \(k\).
The theorem `iterate_add` proves composition of these iterates using
**internal ordinal addition** of finite indices. `Reaches H n m` means that
an internal finite iterate reaches \(m\).

### The structural equivalence

For every \(H:V\to V\) satisfying

\[
\forall n\in\omega_{>0},\quad H(n)\in\omega_{>0},
\]

the following statements are equivalent:

1. For every \(n>1\), there is an internal \(k\in\omega\setminus\{0\}\)
   with \(H^k(n)<n\).
2. Every internal positive \(n\) has a finite iterate equal to one.
3. The relation
   \[
   E_H(y,x)\iff x\in\omega_{>0}\ \land\ x\ne1\ \land\ y=H(x)
   \]
   is well-founded on the internal positive carrier, in Jech's
   set-subset/minimal-element sense.

The new proofs are `firstDescent_iff_terminates`,
`stopped_wellFounded_iff_terminates`, and
`firstDescent_iff_stopped_wellFounded`.

For the forward first-descent implication, strong induction is actual
ordinal induction on the set-coded natural start. Once an iterate is below
the start, the induction hypothesis supplies its finite path to one;
`iterate_add` composes the paths. The reverse implication uses an iterate
equal to one and checks that its index cannot be zero when the start is
greater than one.

The stopped relation is represented by an actual set of ordered pairs in
`stoppedGraph`; its pair-membership theorem proves the intended direction
of every edge. No edge leaves one. This remains true when the unrestricted
arithmetic map itself sends one to four or two.

### First hits and histories

`firstHit_exists` chooses the least element of the **internal set** of
indices reaching one. `FirstHit H n k` includes both endpoint equality and
the assertion that no index below \(k\) already reaches one.

`history H n k` is the restriction of the internal omega-iteration graph
to \(k+1\). `history_isSequence` proves that its domain is exactly that
internal successor ordinal, and `history_value` identifies each recorded
state with the corresponding iterate. This provides genuine finite
graph-coded histories rather than external lists.

### Internal arithmetic and both maps

The internal division theorem by two yields a unique quotient \(q\) with

\[
n=2q\quad\text{or}\quad n=2q+1.
\]

`half_unique` proves uniqueness using the existing finite ordinal division
theorem. The functions are defined by this quotient and its parity test:

\[
T(n)=
\begin{cases}
q&n=2q,\\
3n+1&n=2q+1,
\end{cases}
\qquad
C(n)=
\begin{cases}
q&n=2q,\\
3q+2&n=2q+1.
\end{cases}
\]

The odd shortcut clause is exactly \((3n+1)/2\): the theorem
`odd_ordinary_eq_two_shortcut` proves \(T(n)=2C(n)\) for odd positive
\(n\). `odd_ordinary_even` and `odd_two_steps` then establish that the
intermediate ordinary value is even and \(T(T(n))=C(n)\).

`ordinary_positive` and `shortcut_positive` prove positive-carrier closure.
`ordinaryGraph_isFunctionFrom` and `shortcutGraph_isFunctionFrom` prove
that the corresponding bounded set graphs are total functions from the
internal positive carrier to itself. All structural equivalences above
are specialized to each of these concrete maps.

### The common basin

`ordinary_shortcut_basin_iff` proves pointwise, for every internal positive
\(n\),

\[
(\exists k\in\omega\;T^k(n)=1)
\iff
(\exists j\in\omega\;C^j(n)=1).
\]

The set-equality theorem `ordinary_shortcut_basin_eq` then identifies the
two separated basin sets. The proof handles skipped even intermediates
explicitly. In the compression direction, an odd ordinary intermediate
cannot equal one; stripping its first shortcut step is therefore justified.
No totality assumption about any Collatz orbit enters this proof.

### Calibration results

`ordinary_three` proves \(T(3)=10\), and `shortcut_three` proves
\(C(3)=5\). `ordinary_one` and `shortcut_one` record the unrestricted
values \(T(1)=4\) and \(C(1)=2\), while
`terminal_no_stopped_edge` proves terminality for the stopped relation.

The universal theorem `ordinary_power_two_firstHit` proves, for **every
internal finite ordinal \(k\)**,

\[
T^k(2^k)=1,
\qquad
\forall j<k,\ T^j(2^k)\ne1.
\]

Thus the ordinary first hitting time of \(2^k\) is exactly \(k\), including
the zero-exponent case. This is the planned rank-calibration arithmetic
fact; identification with the generic ordinal rank graph has not yet
been formalized.

## Deliverable files and replay

| File | Purpose |
|---|---|
| `CollatzFirstDescent.lean` | Internal carrier, iteration laws, first-descent and well-foundedness equivalences, basin, first hits, and histories |
| `CollatzArithmetic.lean` | Internal division/parity, concrete maps and graphs, both basins, numerical calibration |
| `CollatzCalibration.lean` | Exact first hitting time of every internal power of two |
| `CollatzAudit.lean` | Axiom audit of all 92 declarations and representation audit of 15 principal roots |
| `build.sh` | Checks the pinned revision, runs normal upstream build, compiles all new modules, and runs audits |
| `receipt.py` | Checks saved build/audit output and creates a hash-based receipt; does not prove mathematics |
| `verification_receipt.json` | Exact scope, tool versions, audit counts, and SHA-256 hashes |
| `*.build.log`, `axiom_audit.log`, `upstream_build.log` | Executed compilation and audit evidence |

With the pinned repository and Lean 4.36.0 available, run:

```bash
bash build.sh /absolute/path/to/jech-formal /absolute/path/to/lake
```

The script runs the normal repository build and explicitly checks the new
modules in its environment. The new research files are separate companions;
they were **not inserted into the upstream `Jech.lean` umbrella**, and no
remote repository was modified or published. The submitted source and logs
are sufficient to replay the extension against the pinned upstream checkout.
The local compiler installation and checkout are intentionally excluded from
the contribution archive.

## Remaining formal obligations

The implemented portion supplies the internal dynamics foundation of
milestone 1, including ordinary/shortcut agreement, first-hit histories,
and the power-of-two first-hit calibration. It does not yet prove:

- The canonical basin rank graph equals the least hitting-time graph, or
  that its height is \(\omega\).
- The finite-multiset expanded computation has exact root rank
  \(\omega^\omega\).
- Soundness/completeness of the executable affine checker inside Lean.
- The all-context rewrite ordinal certificate inside Lean.
- Universal first descent, universal certificate coverage, or Collatz.

These are distinct remaining results. None is hidden among the assumptions
of the completed structural or arithmetic theorems.
