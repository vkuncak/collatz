# Cycle 7: normalized residue certificates and exact affine cutoffs

## Completed and checked

All three new modules compiled successfully against Jech revision
`d1e620e5f5ba43c73579f1689542a2fde6886944`, using Lean 4.36.0 and no Mathlib.
The complete replay rebuilt eight earlier mathematical dependencies into
this new directory, then checked the new modules and their audit module.
It exited with status zero.

The new contribution contains **31 public declarations: 24 theorems and
7 definitions**. Every declaration was both printed for kernel axioms and
included in the upstream representation audit. The only reported kernel
axioms are `propext`, `Classical.choice`, and `Quot.sound`. All mathematical
objects have type `V` under the explicit hypothesis
`[ConLeche.SetTheory V]`. Every finite number, coefficient, modulus,
quotient, remainder, word position, and iteration count used by a theorem
belongs to the internal set `omega` where required.

The replay also checked all **79 recorded source and log hashes** in the
six earlier formal verification receipts. Earlier audited files are
unchanged. The new receipt records 19 source/build/audit hashes and eight
earlier source hashes.

## 1. Normalized division and progression equivalence

`CollatzResidues.lean` defines `finiteQuotient D n` and
`finiteRemainder D n` by selecting the unique witnesses from the pinned
upstream `finiteOrdinal_division` theorem. For internal finite `D>0`
and `n`, `finiteDivision_spec` proves

\[
n=Dq+r,\qquad q\in\omega,\qquad r<D,
\]

with uniqueness of both witnesses. The definitions return zero outside
the valid input domain; every theorem about division exposes the domain
conditions explicitly.

`HasFiniteRemainder D r n` is the internal relation
`exists q in omega, n=D*q+r`. For a normalized `r<D`,
`finiteRemainder_eq_iff` identifies this relation with equality of the
selected normalized remainder. The arithmetic lemma
`sameRemainder_progression` proves that two such representations, with
`m<=n`, give `n=m+D*t` for an internal finite `t`. Its converse is also
proved.

The dyadic specialization is the exact equivalence

\[
\begin{aligned}
&n\in\omega,\quad m\le n,\quad
  \operatorname{rem}_{2^d}(n)=r\\
&\hspace{20mm}\Longleftrightarrow\quad
  \exists t\in\omega,\ n=m+2^dt,
\end{aligned}
\]

assuming `d,m` are internal finite ordinals, `r<2^d`, and
`rem_(2^d)(m)=r`. This is theorem `finiteRemainder_dyadic_iff`.
It connects ordinary normalized residue syntax to the exact progression
interface already checked in Cycle 5.

## 2. A least eligible member of the encoded cutoff class

`CollatzResidueCertificates.lean` defines the internal set

\[
E(D,r,L)=\{n\in\omega:L\le n\ \text{and}\ \operatorname{rem}_D(n)=r\}.
\]

For `D>0`, `r<D`, and finite `L`, this set is nonempty: `D*L+r`
is an explicit member. Its least member exists by the well-order of
the internal `omega`. The function `leastEligibleResidue D r L`
selects that member; its membership, finiteness, leastness, and positivity
when `L>0` are proved.

Let

\[
m=\operatorname{leastEligibleResidue}(2^d,r,L).
\]

Theorem `eligibleDyadicClass_iff_progression` proves the exact set
characterization

\[
\boxed{n\in E(2^d,r,L)\quad\Longleftrightarrow\quad
       \exists t\in\omega,\ n=m+2^dt.}
\]

This construction does not assume any Collatz descent. The representative
may exceed the modulus. No condition such as `d>=bit_length(n)` is
introduced.

The representative is presently defined by internal leastness and
classical choice. A verified executable implementation of its usual
ceiling-division formula is a separate refinement task.

## 3. An internal finite-certificate soundness theorem

Cycle 4 derived the actual affine iterate equation of a guarded finite
parity word. Cycle 5 proved that all length-`k` guards propagate from
`m` to `m+2^d*t` when `k<=d`. The new exact residue-class equivalence
now supplies that progression hypothesis from the encoded modulus,
residue, and lower cutoff.

The new `eligibleDyadicClass_guarded_word` and
`eligibleDyadicClass_affine_equation` therefore prove, for every member
of `E(2^d,r,L)`, the parity guards and the actual identity

\[
2^k C^k(n)=A_w n+b_w
\]

from a guarded word checked only at the least eligible representative.
Here `C` is the previously defined internal shortcut Collatz map, and
`A_w,b_w` are the previously checked internal finite-word evaluator.

`ValidDyadicCertificate d r L word k` requires:

1. `d,k` are internal finite ordinals, with `0<k<=d`;
2. `r<2^d` and `L` is positive;
3. `word` is a guarded length-`k` parity word at the constructed least
   eligible member `m`;
4. its evaluated coefficients satisfy the strict test
   `A_w*m+b_w<2^k*m`.

The principal theorem `validDyadicCertificate_sound` proves

\[
\boxed{\operatorname{ValidDyadicCertificate}(d,r,L,w,k)
\ \Longrightarrow\
\forall n\in E(2^d,r,L),\quad n>0\ \land\
\exists j\in\omega\setminus\{0\},\ C^j(n)<n.}
\]

The witness in the proof is the supplied `k`. The stronger intermediate
theorem states `C^k(n)<n` directly. A second interface,
`eligibleDyadicClass_descent_of_representative`, accepts a proved actual
`k`-step descent at `m` instead of an explicitly supplied word and affine
test.

Thus the internal soundness proof now includes normalized residues,
eligibility cutoffs, least representatives, representative parity guards,
the affine evaluator, and class-wide actual descent. The executable
Python certificate format and checker have not been formally identified
with this internal validity predicate.

## 4. The exact strict affine cutoff

`CollatzExactCutoff.lean` uses the same internal finite division to
formalize the exact cutoff used by the generalized terminal ladders.
Write the denominator in subtraction-free form

\[
D=A+\delta,\qquad \delta>0.
\]

For internal finite `A,b,delta,n`, theorem
`affine_threshold_iff_exact_cutoff` proves

\[
\boxed{A n+b<(A+\delta)n
\quad\Longleftrightarrow\quad
\operatorname{succ}\!\left(\operatorname{quotient}_\delta(b)\right)\le n.}
\]

The named cutoff is `affineStrictCutoff delta b`. It is always an
internal positive natural on the valid division domain. With an actual
finite endpoint equation `D*x=A*n+b`, the theorem
`affine_exact_cutoff_sound` strengthens the result to

\[
\boxed{x<n\quad\Longleftrightarrow\quad
\operatorname{affineStrictCutoff}(\delta,b)\le n.}
\]

In ordinary integer notation this is the exact boundary
`floor(b/(D-A))+1`. Restricting inputs to at least two adds the independent
guard `2<=n`, yielding the mathematical condition used by
`max(2, b//(D-A)+1)`. The theorem checks strictness at the equality
boundary; an equal endpoint is excluded.

This result is an internal mathematical division theorem. It does not
yet certify the implementation of Python `//`, subtraction, `max`, or
the serialization of those fields.

## 5. Proof and representation boundaries

The assumptions are explicit: the ambient `SetTheory V` instance, the
displayed finite-domain conditions, a supplied guarded finite word, and
its strict representative threshold. The proof does not postulate a
Collatz axiom, the existence of a successful certificate for every input,
or the totality of an orbit search.

The representation audit follows all 31 public roots using the pinned
upstream auditor and its documented bootstrap cuts. It excludes direct
or transitive uses of `Nat`, `Int`, `Rat`, `List`, `Fin`, `Quotient`, and
`ConLeche.SetTheory.vnat` in that audit. This supports the stated internal
representation discipline. It is not an independent consistency or
conservativity proof for the upstream foundations.

Remaining tasks include the concrete checker/compiler refinement,
an executable normalized-residue construction from a parity word,
verified extraction of the choice-defined functions, formalization of
the terminal-ladder parser and its size bounds, and universal coverage.
The new result adds a finite certificate bridge. It does not establish
that large ordinals are necessary for Collatz or that the conjecture
holds for all positive integers.

## 6. Reproduction and deliverables

Run from the project parent:

```sh
bash collatz_ordinal/formal_cycle7/build.sh
```

Optional positional arguments specify the pinned Jech checkout, the Lake
binary, and the project directory. The script checks the upstream
revision, executes `lake build`, compiles all eight earlier dependencies
and all three new modules into `formal_cycle7`, runs the complete axiom
and representation audit, and validates the previous receipts before
writing `verification_receipt.json`.

`deliverable_files.json` lists the sources, report, review, build scripts,
version information, receipt, and logs to archive. The toolchain,
upstream checkout, and generated `.olean` objects are excluded. The
pin refers to <https://github.com/vkuncak/jech-formal> at the revision
given above; no upstream source changes were needed.
