# Cycle 3: internal affine endpoint and transport soundness

## Completed bridge and exact scope

The arithmetic core of affine-certificate descent is now kernel checked
inside the Jech companion's set universe. The new theorems propagate a
strict affine threshold from a lower representative to every eligible
larger input, infer descent of the exact affine output, and compose two
blocks while retaining the original numerical target.

The development also connects these statements to **actual internal
shortcut iterates**, with the exact block identities made explicit premises.
A concrete positive-even family instantiates the new criterion directly
from the internal shortcut definition.

This is a complete formalization of these endpoint and transport lemmas.
It is **not yet a formal correctness theorem for the complete Python
certificate checker**. The general parity-word evaluator, residue
compatibility, least eligible representative construction, certificate
encoding/acceptance predicate, and their bridges to the exact iterate
identities remain to be formalized.

## 1. Mathematical interface

All parameters A, b, d, m, n, and x are members of the internal omega.
Their comparisons use set inclusion and membership, and their arithmetic
uses the already formalized finite ordinal addition and multiplication.

Define

\[
\operatorname{affineNumerator}(A,b,n)=A n+b,
\qquad
\operatorname{AffineEquation}(A,b,d,n,x)\iff d x=A n+b.
\]

The principal theorem `affine_descent_sound` proves

\[
\boxed{
m\le n,\quad A m+b<d m,\quad d x=A n+b
\quad\Longrightarrow\quad x<n.
}
\]

Every displayed variable has an internal-natural hypothesis. The criterion
uses the subtraction-free strict form A*m+b<d*m. For the intended finite
arithmetic certificate, this is the usual endpoint criterion expressed
without introducing an internal subtraction operation.

The theorem does not need a separate hypothesis A<d:
`affine_threshold_implies_contraction` proves that it follows from the
strict base inequality. Thus the explicit contracting-slope test used by
the executable checker is compatible with the formal result and can be
supplied as an additional verified condition.

The strict inequality is essential. The separately checked
`affine_equal_endpoint` theorem says that d*x=d*n with nonzero d implies
x=n. An equality boundary therefore cannot be treated as descent.

### Proof structure

If A>=d, multiplication monotonicity and nonnegativity of b give
d*m<=A*m+b, contradicting the strict base inequality. Thus A<d.

For n>=m, the existing ordinal remainder theorem supplies an internal
finite t with n=m+t. Finiteness of t is proved from t<=n and transitivity
of omega. Finite commutativity then gives

\[
A n+b=(A m+b)+A t
<d m+A t
\le d m+d t=d n.
\]

Substituting d*x=A*n+b gives d*x<d*n. If x>=n, monotonicity would give
d*x>=d*n, a contradiction. Every step is a Lean proof over the internal
objects; no external-natural computation is used to discharge the argument.

## 2. Uniform class soundness and actual dynamics

`affine_class_descent` quantifies over an arbitrary eligibility predicate
on internal integers and an output assignment. Its hypotheses state that,
for every positive eligible n:

- m<=n;
- the output is an internal natural;
- d*output(n)=A*n+b.

Together with the fixed strict threshold at m, the conclusion is
output(n)<n for **every member of the class**. Actual leastness of m is
stronger than the lower-bound property needed by this arithmetic lemma.

`shortcut_affine_class_descent` specializes the output to the existing
internal iterate C^k(n). Its finiteness follows from the earlier proof that
the shortcut preserves positive integers. The exact affine iterate identity
is retained as an explicit hypothesis; it is not silently supplied by an
unimplemented parity checker.

`shortcut_affine_firstDescent_on_class` additionally assumes the internal
step index k is nonzero and produces a positive finite first-descent witness
for every eligible input. “First descent” here means an iterate below the
start, not necessarily the least index with that property.

The eligibility predicate is a Lean predicate on the internal objects, as
permitted by the project's existing proof organization. This cycle does not
construct an internal dyadic residue-class graph or encode a general parity
word as a finite internal sequence.

## 3. Composition preserves the original target

The theorem `affine_equation_compose` proves, for internal finite
coefficients and states,

\[
d x=A n+b,\qquad e y=U x+c
\]

imply

\[
\boxed{(de)y=(UA)n+(Ub+dc).}
\]

Its proof is the exact finite arithmetic calculation

\[
(de)y=d(Ux+c)=U(dx)+dc=(UA)n+Ub+dc.
\]

Composition requires no descent assumption. The intermediate value x is
allowed to exceed the original n.

`composed_affine_descent` then applies the strict threshold to the composed
coefficients at a lower representative m of the **original n**:

\[
(UA)m+(Ub+dc)<(de)m,
\qquad m\le n
\quad\Longrightarrow\quad y<n.
\]

The target never changes to x. In particular, neither a later decrease
y<x nor contraction of the composed multiplier alone replaces this full
original-target inequality.

`shortcut_affine_equation_compose` links the calculation to internal
iteration composition at k+j. Its assumptions are exact formulas for the
first iterate C^k(n) and for the j-step iterate starting there.
`shortcut_composed_affine_class_descent` proves the resulting inequality
C^(k+j)(n)<n uniformly on any eligibility predicate whose lower-bound and
both block identities are established. Checking that the original residue
and parity guards imply those two formulas is a remaining obligation.

## 4. Concrete even-family instantiation

The new criterion is exercised on every internal positive even n, with

\[
A=1,\quad b=0,\quad d=2,\quad m=2.
\]

The strict base test is 2<4. Positive even inputs satisfy 2<=n, and the
actual shortcut definition supplies 2*C(n)=n. Therefore the new affine
soundness theorem yields C(n)<n. The theorem `even_family_firstDescent`
records the witness at the internal index one.

This instantiation proves its exact block identity from the implemented
internal arithmetic rather than assuming a general parity-word identity.
It does not claim that the remaining odd-word families have been formally
connected to the checker yet.

## 5. Verification and files

- Pinned Jech revision: `d1e620e5f5ba43c73579f1689542a2fde6886944`.
- Lean 4.36.0, matching the upstream toolchain specification.
- The normal upstream `lake build` passed again.
- The two required prior modules were rebuilt into this cycle's directory;
  prior source, compiled files, and logs were not modified.
- All three new mathematical modules compiled with `autoImplicit=false`
  and `warningAsError=true`.
- All **21 new public declarations** were axiom-audited: **19 theorems and
  2 definitions**.
- The representation audit passed **11 principal roots**, excluding
  `Nat`, `Int`, `Rat`, `List`, `Fin`, `Quotient`, and
  `ConLeche.SetTheory.vnat`, with the upstream auditor's documented
  bootstrap boundaries.
- The only reported kernel axioms are `propext`, `Classical.choice`, and
  `Quot.sound`.
- The complete replay script ran with exit code zero.

There are no mathlib imports, added mathematical axioms, proof placeholders,
or host-natural substitutes for the internal carrier. The explicit
`[ConLeche.SetTheory V]` hypothesis and inherited universe/Infinity
bootstrap remain in force. The audit is dependency evidence, not a claim
of conservativity over weaker foundations.

| File | Purpose |
|---|---|
| `CollatzAffineSoundness.lean` | Strict threshold propagation, endpoint soundness, and class/iterate interfaces |
| `CollatzAffineTransport.lean` | Exact composition and descent below the original target |
| `CollatzAffineExamples.lean` | Actual positive-even-family instantiation |
| `CollatzCycle3Audit.lean` | Axiom and representation audit |
| `build.sh`, `receipt.py` | Reproducible compilation and evidence checks |
| `verification_receipt.json` | Scope, tool versions, counts, and exact source/log hashes |
| Build and audit logs | Executed verification evidence |

Replay using the pinned checkout and the prior cycle-1 source directory:

```bash
bash build.sh /absolute/path/to/jech-formal /absolute/path/to/lake /absolute/path/to/prior/formal
```

## Remaining formalization boundary

The completed result is **class-wide endpoint and transport soundness
under explicit formulas and lower bounds**, with one concrete even family.
The following remain open formalization obligations:

1. Internal finite parity-word syntax and its affine recurrence.
2. The exact word-to-residue correspondence and joint compatibility under
   block composition.
3. Construction and specification of the least eligible representative.
4. Internal certificate records and an acceptance predicate connected to
   all fields validated by the Python checker.
5. Derivation of the general iterate identities required by the new
   endpoint theorems.
6. Completeness or universal coverage of any certificate selection method.

Universal Collatz termination is not a premise or a conclusion of these
arithmetic bridge theorems. No claim that every accepted executable
certificate is already covered by a complete Lean checker-correctness
theorem is made.
