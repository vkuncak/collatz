# Cycle 5: internal dyadic guards and progression-wide certificates

## Completed result

The finite parity guards required by cycle 4 now transfer from one
representative to an entire internal dyadic progression. If

\[
n=m+2^d t,\qquad t\in\omega,\qquad k\le d,
\]

then every actual shortcut parity at an index i<k agrees with that of m.
Consequently, a length-k word checked only at m gives the exact affine
iterate equation at **every** such n. If its strict endpoint threshold
holds at m, it proves descent below n throughout the progression.

The strongest direct consequence is

\[
\boxed{
C^k(m)<m,\quad m>0,\quad k\le d,\quad n=m+2^d t
\quad\Longrightarrow\quad C^k(n)<n.
}
\]

All lengths, indices, starts, multipliers, and arithmetic operations in
these statements are internal to the Jech set universe. Both new modules
compile, and every one of their 22 public declarations passes the axiom
and representation audits.

This closes the semantic parity-guard boundary for classes presented as
nonnegative dyadic progressions. It does not yet formalize the executable
checker's normalized residue fields, least-representative computation,
complete acceptance predicate, or universal coverage.

## 1. Representation and exact scope

The new predicate is

\[
\operatorname{DyadicProgression}(m,d,n)
\iff
\exists t\in\omega:\ n=m+2^d t.
\]

It is a predicate on internal set objects `V`, with `omega` the internal
natural-number set. Addition, multiplication, and exponentiation are the
already formalized ordinal operations restricted to finite ordinals.
No host-natural representation or internal subtraction is introduced.

For finite m,d, the new lemmas establish that every progression member
is finite and lies above m. If m is positive, every progression member
is positive. The progression includes m itself at t=0, so m is its least
member without any normalization assumption.

The mathematical class is the nonnegative tail starting at m with step
2^d. The present theorem does not require m<2^d. Connecting this
presentation to encoded data of the form “n has normalized residue r
modulo 2^d and n is above a supplied cutoff” remains a separate formal
representation task. That task includes computing the appropriate least
eligible m from those encoded fields.

The map C is the existing internal shortcut map. Finite iteration refers
to that map; the earlier basin and transfer constructions handle stopping
at one separately.

## 2. One-step parity stability

`CollatzDyadicArithmetic.lean` proves

\[
\operatorname{half}(m+2t)=\operatorname{half}(m)+t
\]

for every pair of internal naturals m,t. The proof reuses the checked
specification and uniqueness of the internal quotient by two. The even
and odd forms of m give the two possible remainders directly.

The theorem `even_add_two_mul_iff` then establishes

\[
m+2t\text{ is even}\quad\Longleftrightarrow\quad m\text{ is even}.
\]

Finite addition cancellation is justified using finite commutativity and
the upstream ordinal left-cancellation theorem. No commutativity claim
is made for unrestricted infinite ordinal arithmetic.

The two actual shortcut branches satisfy

\[
\begin{aligned}
C(m+2t)&=C(m)+t &&\text{when }m\text{ is even},\\
C(m+2t)&=C(m)+3t &&\text{when }m\text{ is odd}.
\end{aligned}
\]

These equalities follow from the implemented internal shortcut definition
and the proved half formula. They are not assumed affine descriptions.

The arithmetic identity

\[
2^{d+1}t=2(2^dt)
\]

therefore yields `shortcut_dyadic_lift_step`: one actual shortcut step
turns a progression of depth d+1 into one of depth d. Its new nonnegative
finite multiplier is t in the even branch and 3t in the odd branch.

## 3. Finite prefixes consume dyadic depth

The invariant `iterate_dyadicProgression` states that

\[
n=m+2^{j+d}t
\quad\Longrightarrow\quad
\exists u\in\omega:\ C^j(n)=C^j(m)+2^d u.
\]

Its proof uses internal natural induction on j. In the successor case,
the ordinal index identity

\[
(j+1)+d=j+(d+1)
\]

lets the induction hypothesis leave one additional unit of depth. The
one-step result consumes that unit. Positivity of the representative's
actual iterates is supplied by the earlier checked shortcut dynamics.

Only existence of the nonnegative internal multiplier u is needed here.
The proof does not need an internal expression d-j or a separate odd-step
count. After parity matching is established, the cycle-4 word evaluator
provides the exact affine coefficients.

For any i<d, internal finite arithmetic supplies an r with

\[
d=(i+1)+r=i+(r+1).
\]

The iteration invariant then makes the difference at index i an even
increment. `dyadicProgression_prefix_parity` consequently proves

\[
\boxed{
i<d\quad\Longrightarrow\quad
C^i(n)\text{ is even}\ \Longleftrightarrow\ C^i(m)\text{ is even}.
}
\]

### Why an endpoint parity needs one extra bit

A word of length k checks indices 0 through k-1. Its entire parity guard
therefore transfers when k<=d. Preserving the parity at its endpoint k
requires the strictly stronger k<d. This is the exact internal distinction
behind the extra endpoint bit used to preserve maximality of a phase's
final even run in the executable transfer checker.

The new lemma proves endpoint parity agreement under that extra depth.
It does not by itself define or verify an encoded maximal-phase record;
that record would also need its run and boundary conditions.

## 4. A representative's guards certify the full progression

Recall that `GuardedParityWord word length m` consists of an internal
function graph into two and all semantic parity tests on the actual
finite prefix starting at m.

`dyadicProgression_guarded_word` has the essential interface

```lean
(hm : Positive m)
(hd : depth ∈ˢ omega)
(hkd : length ⊆ˢ depth)
(hguard : GuardedParityWord word length m)
(hprog : DyadicProgression m depth n)
  : GuardedParityWord word length n
```

Thus there is no separate per-input guard assumption for n. Its finite
parities are derived from the representative's guards and the progression
condition.

`dyadicProgression_affine_equation` combines this with the previously
checked evaluator to obtain

\[
2^kC^k(n)=A_k n+b_k
\]

throughout the progression, where A_k and b_k are the internal evaluator's
coefficients for the fixed word.

The theorem `dyadicProgression_descent` applies the previous endpoint
soundness result. Its strict scalar condition is

\[
A_km+b_k<2^km.
\]

Since m<=n is already a proved property of every progression member,
the conclusion is

\[
C^k(n)<n.
\]

`dyadicProgression_firstDescent_on_class` additionally assumes k is
nonzero and packages this as a positive finite first-descent witness for
every progression member. Its witness is the fixed length k. As in the
earlier first-descent interface, this means an iterate below the start;
it does not claim that k is the least such index.

## 5. Any known finite descent opens a dyadic class

`guarded_word_threshold_iff_descent` proves that for a word which actually
matches the representative,

\[
A_km+b_k<2^km
\quad\Longleftrightarrow\quad
C^k(m)<m.
\]

The forward implication is endpoint soundness. For the reverse implication,
2^k is nonzero, so multiplication strictly preserves the representative's
descent inequality. The exact guarded affine identity then rewrites its
left side into the threshold expression.

The earlier `actualParityWord m k` construction provides a matching word
for every prescribed finite prefix. The new theorem
`dyadicProgression_descent_of_representative` therefore has no supplied
word or parity-guard premise:

\[
\begin{aligned}
&m>0,\quad k,d\in\omega,\quad k\le d,\\
&C^k(m)<m,\quad n=m+2^d t\text{ for some }t\in\omega\\
&\hspace{20mm}\Longrightarrow C^k(n)<n.
\end{aligned}
\]

This is a certificate-extension theorem from a **known finite witness**.
It does not produce a finite descent index for an arbitrary representative.
Its proof does not assume Collatz termination, and its conclusion does not
establish universal coverage.

## 6. Verification and reproducibility

The complete replay script finished with exit code zero.

| Check | Result |
|---|---|
| Pinned upstream commit | `d1e620e5f5ba43c73579f1689542a2fde6886944` |
| Toolchain | Lean 4.36.0 and matching Lake |
| Normal upstream `lake build` | Passed |
| Prior modules rebuilt into this cycle | Six |
| New mathematical modules | Two, both passed with warnings as errors |
| Public declarations axiom-audited | 22: 21 theorems and 1 definition |
| Representation audit | All 22 new public declarations passed |
| Kernel axioms reported | `propext`, `Classical.choice`, `Quot.sound` |
| Prior source/log hashes rechecked | All 50 preserved across cycles 1–4 |

The representation auditor excludes `Nat`, `Int`, `Rat`, `List`, `Fin`,
`Quotient`, and `ConLeche.SetTheory.vnat`, with its documented bootstrap
boundaries. There are no mathlib imports, added mathematical axioms, proof
placeholders, or host-natural substitutes for the internal objects.

The explicit `[ConLeche.SetTheory V]` hypothesis and inherited universe
and Infinity bootstrap remain in force. These audits are dependency
evidence, not first-order conservativity results.

Earlier sources, compiled files, logs, and receipts were left untouched.
The new build recreates its six prior dependencies inside the cycle-5
directory. The receipt verifies all hashes recorded in the four previous
receipts and also records those receipts' hashes.

| File | Purpose |
|---|---|
| `CollatzDyadicArithmetic.lean` | Internal half/parity stability and the two actual shortcut lift formulas |
| `CollatzDyadicProgressions.lean` | Iterated depth invariant, all prefix guards, exact affine identities, and progression-wide descent |
| `CollatzCycle5Audit.lean` | Every public declaration's axioms and representation dependencies |
| `build.sh`, `receipt.py` | Complete replay and evidence checks |
| `verification_receipt.json` | Exact scope, versions, hashes, and prior-artifact preservation |
| Build and audit logs | Executed verification evidence |

Replay with the prior source directories present:

```bash
bash build.sh /absolute/path/to/jech-formal /absolute/path/to/lake /absolute/path/to/collatz_ordinal
```

The deliverable manifest includes sources and verification evidence.
It excludes compiled objects, the upstream checkout, and the toolchain.

## Remaining formalization boundary

The checked bridge is now

\[
\begin{gathered}
\text{representative's finite guards}
+\text{ dyadic progression and sufficient depth}\\
\Downarrow\\
\text{all actual input guards}
\Longrightarrow\text{exact affine iterate equation}\\
\Downarrow\quad\text{strict threshold at the representative}\\
\text{positive-time descent throughout the progression}.
\end{gathered}
\]

The remaining tasks include normalized residue/remainder syntax, the
least-representative computation from encoded cutoff data, full
certificate-record acceptance and executable refinement, and the concrete
selector hierarchy's coverage. A known finite descent now transfers to
an entire progression in the kernel-checked development; existence of
such a descent for every starting input remains unresolved.
