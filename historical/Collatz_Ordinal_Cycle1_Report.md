# Collatz from the viewpoint of ordinals: executed research results

**6 December 2026**

## Outcome

The first experiment in the supplied plan has been executed, with additional
mathematical results. There are kernel-checked Lean theorems about the
internal positive integers, two executable certificate checkers, a uniform
infinite family of arithmetic descent certificates, exact natural ranks for
the rewrite subsystem, and an integrated checkpoint machine with a ranking
below omega cubed.

The work does not prove universal Collatz termination. Its strongest
contribution to the ordinal approach is a sharper separation of tasks:
administrative rewriting has an independently computable finite rank;
unbounded certified arithmetic blocks fit into a small transfinite ranking;
the remaining difficulty is complete arithmetic coverage, or a different
independently justified system of obligations that supplies it.

The improvements below are relative to the plan's baseline. No priority
claim relative to the research literature is made. Previously published
equivalences are identified as such. The complete source bundle contains
detailed component proofs, code, test logs, and build/audit records.

## 1. What was formalized and actually checked

The formalization uses the Jech companion at commit
`d1e620e5f5ba43c73579f1689542a2fde6886944`, with Lean 4.36.0 and no mathlib.
The repository's ordinary build completed successfully. The new research
modules are separate prospective material, in namespace `CollatzOrdinal`.

The mathematical carrier is the project's internal set of positive
elements of omega. States, iteration indices, finite histories, step
graphs, and basin sets are internal objects. These are not theorems
substituting Lean's external `Nat` for the requested set universe.

The following results passed kernel checking:

| Result | Scope |
|---|---|
| First descent iff universal termination | Every map preserving the internal positive carrier |
| Stopped-edge well-foundedness iff universal termination | The internal relation oriented with the next state below its predecessor |
| Ordinary and shortcut maps | Internal quotient/remainder construction, parity, positive closure, and total step graphs |
| Ordinary/shortcut basin equality | Both pointwise reachability equivalence and equality of the internal basin sets |
| First hitting times and finite histories | A least internal time exists for every terminating input; histories have the appropriate finite ordinal domains |
| Terminal convention | The stopped relation has no edge out of 1 |
| Arithmetic calibrations | Ordinary 3 maps to 10; shortcut 3 maps to 5 |
| Powers of two | The first ordinary hitting time of internal 2^k is exactly internal k |

For example, the principal generic statement has the mathematical form

\[
\bigl[\forall n>1\ \exists k>0\ H^k(n)<n\bigr]
\quad\Longleftrightarrow\quad
\bigl[\forall n>0\ \exists k\ H^k(n)=1\bigr],
\]

under the explicit assumption that H preserves the positive carrier.
Strong induction on the internal ordinal n proves the forward implication.
The reverse implication uses the trajectory endpoint 1. The implementation
constructs and composes the internal iteration graphs needed for this
argument.

The axiom audit covers 71 theorems and 21 definitions, all 92 new public
declarations. The only
Lean axiom names reported are `propext`, `Classical.choice`, and `Quot.sound`;
the set-theory interface `[SetTheory V]` remains an explicit theorem
parameter. There are no added conjecture axioms or placeholder proofs.
A representation audit of 15 main roots excludes the prohibited external
number/sequence representations. Concrete numerical examples use the
existing embedding of fixed numerals, rather than replacing the carrier.

This does **not** mean the arithmetic certificate checker, rewrite checker,
or omega-cubed checkpoint construction has been kernel formalized. Those
have mathematical proofs and executable validation. The exact ordinal rank
graph on the basin and the internal multiset-root construction also remain
future Lean work. This boundary is recorded in the formalization report.

## 2. Arithmetic certificates: a complete checker for each supplied witness

Write C for the shortcut map, with even branch n/2 and odd branch
(3n+1)/2. Computational runs stop at 1. Unrestricted iteration is used only
for finite affine identities.

A length-k parity word has one compatible residue modulo 2^k. If it has
s odd steps, its affine identity is

\[
C^k(n)=\frac{3^s n+b}{2^k},\qquad b\ge0.
\]

Appending an even step preserves b and s; appending an odd step replaces b
by 3b+2^k and increments s. To determine the compatible residue, lift the
previous residue in its two possible ways. The two affine values differ
by the odd number 3^s, so exactly one lift has the requested next parity.
This proves the residue correspondence by induction. It is the classical
parity-cylinder framework associated with Terras [1].

The checker accepts a dyadic class modulo 2^ell, a compatible word with
1<=k<=ell, and the **actual least eligible representative** m only if

\[
2^k>3^s,
\qquad (2^k-3^s)m>b.
\]

It recomputes the residue and all affine constants. For every eligible
n>=m the same strict inequality holds, proving C^k(n)<n for the entire
class. A numerical sample is never substituted for this symbolic test.

Conversely, given a finite descent witness for a fixed n>1, its affine
formula must have contracting slope. Refining the modulus until 2^ell>n
makes n itself the least eligible representative. The checker then accepts.
Thus accepted-certificate existence for an individual input is equivalent
to that input having a finite first descent. The theorem does not establish
that all inputs have such a witness.

The negative endpoint test is retained: the odd-even word gives
(3n+1)/4 on 1 modulo 4. Including 1 makes the strict margin zero, so the
checker rejects. Restricting to inputs above 1 makes the least representative
5 and the same class passes. Other tests reject wrong residues, incorrect
affine constants, false least representatives, and malformed fields.

## 3. An infinite family beyond the baseline classes

For each h>=2 define

\[
q_h=\min\{q\ge1:2^q(2^h-1)>3^h-1\},
\qquad
r_h=(3^h)^{-1}\pmod{2^{q_h}},
\]

where 1<=r_h<2^q_h. The construction is independently total: q_h<=h,
because 4^h-3^h>2^h-1 for h>=2. No Collatz trajectory is searched to
compute h, q_h, or the inverse residue.

**Theorem.** Every positive integer in the class

\[
n\equiv2^h r_h-1\pmod{2^{h+q_h}}
\]

has h consecutive odd shortcut steps followed by at least q_h even steps,
and satisfies

\[
C^{h+q_h}(n)
=\frac{3^h n+(3^h-2^h)}{2^{h+q_h}}<n.
\]

**Proof.** Write n=2^h a-1 with a congruent to r_h modulo 2^q_h. The
integer a is positive and odd. Direct induction gives

\[
C^j(n)=3^j2^{h-j}a-1\quad(0\le j\le h).
\]

The first h inputs are odd. The final value 3^h a-1 is divisible by
2^q_h, allowing the stated even steps. The endpoint is
(3^h a-1)/2^q_h. By definition of q_h,

\[
2^{h+q_h}-3^h>2^{q_h}-1.
\]

Multiplying by a>=1 gives precisely the strict endpoint inequality.
This proof covers every member of each class and every h>=2.

| h | q_h | Certified residue class | Shortcut steps |
|---:|---:|---|---:|
| 2 | 2 | 3 modulo 16 | 4 |
| 3 | 2 | 23 modulo 32 | 5 |
| 4 | 3 | 15 modulo 128 | 7 |
| 5 | 3 | 95 modulo 256 | 8 |
| 6 | 4 | 575 modulo 1024 | 10 |
| 7 | 5 | 383 modulo 4096 | 12 |
| 8 | 5 | 255 modulo 8192 | 13 |

For a concrete improvement over the supplied examples, all a>=0 satisfy

\[
32a+23\to48a+35\to72a+53\to108a+80
\to54a+40\to27a+20<32a+23.
\]

The h classes are disjoint, because their members have v_2(n+1)=h.
Together with the even and 1-modulo-4 classes, their natural density is

\[
\frac34+\sum_{h=2}^{\infty}2^{-(h+q_h)}
\approx0.8568627488379457.
\]

This improves the explicit baseline union's density 13/16, not the
literature's stopping-time results. The exact rational sum through h=64 is
recorded in the JSON evidence. Its omitted tail is at most 2^-65; that
error bound belongs to the exact rational, not the rounded decimal above.
These are classes with proved descent below their starts. Descent in a
proper subset does not by itself prove convergence of all members to 1.

The full endpoint condition is deliberate. If one merely assumes
delta=2^(h+q)-3^h>0 and the inverse congruence for a, the endpoint is
automatically **at most** the start: the difference numerator
delta*a-(2^q-1) is a multiple of 2^q greater than -2^q. Equality is the
cycle equation delta*a=2^q-1. The uniform family avoids assuming this
equation has no solutions by imposing a condition that ensures strictness.

## 4. The rewrite subsystem needs only natural ranks

The eleven-rule mixed binary-ternary system is the one of Yolcu, Aaronson,
and Heule [2]. A legal word LwR starts at 1; binary digits f,t apply
2x and 2x+1, and ternary digits 0,1,2 apply 3x,3x+1,3x+2.
Nine rules change representation, fR->R performs an even shortcut step,
and tR->2R performs an odd shortcut step.

Let d count ternary digits, b count binary digits, and i count pairs with
a binary digit to the left of a ternary digit. The plan's ordinal measure
omega^2*d+omega*i+b works for the ten rules omitting tR->2R.
We checked it and found a stronger quantitative certificate:

\[
\boxed{R(w)=d(w)^2+2d(w)+i(w)+b(w).}
\]

This natural number decreases on **every** permitted step in **every**
left and right context, including noncanonical strings.

For context p _ s, write Dp=d(p), Ds=d(s), and Bp=b(p). The exact changes
are:

| Rule | R(after)-R(before) |
|---|---:|
| Any of the six adjacent radix swaps | -1 |
| L0->Lt | -2Dp-Ds-Bp-2 |
| L1->Lff or L2->Lft | -2Dp-Bp-1 |
| fR->R | -Ds-1 |
| Excluded odd rule tR->2R | 2Dp+Ds+Bp+2 |

Every context count is nonnegative, so the first ten rule differences are
strictly negative. This proves both termination and the explicit derivation
bound R(w). The checker derives the formulas from the rule strings and
checks their coefficients, rather than relying on bounded enumeration.

### An exact rank read from the finite representation

There is a sharper result for legal words. For each ternary digit, compute
the integer value of the prefix immediately before it. Set

\[
A(LwR)=\sum_{\text{ternary positions }j}
\operatorname{bitlength}(\operatorname{prefixValue}_j).
\]

This is one finite scan of the input word. It does not use a stopping-time
oracle. Every administrative rule decreases A by exactly one.

For an adjacent swap, the ternary contribution changes from
bitlength(2x+e) to bitlength(x), where e is 0 or 1. The difference is one.
All later prefix values are preserved by the radix identity. A leading
conversion removes the contribution bitlength(1)=1. These are all cases.
The even boundary rule leaves A unchanged.

Consequently

\[
\boxed{D(LwR)=A(LwR)+v_2(\operatorname{decode}(LwR))}
\]

is the **exact** ten-rule derivation rank. Every step lowers it by one.
The normal forms are binary representations of odd integers, precisely
the states with D=0. Every maximal derivation therefore has exactly D
steps. A itself is the exact cost of administrative normalization to the
unique binary representation.

The cost is quadratically bounded in the original interior length:

\[
i+\frac{d(d+1)}2\le A\le i+d^2\le(b+d)^2.
\]

To obtain these bounds, count the d leading conversions. With d_current
ternary digits remaining, each creates either d_current-1 or
2(d_current-1) new inversions, and each adjacent swap consumes one inversion.
The quadratic lower bound shows that a uniform linear bound would fail.

### The unresolved odd increase is explicit

When tR->2R fires at an odd decoded n>1, the value preceding its trailing
binary digit is (n-1)/2. Thus

\[
D(w')-D(w)
=\operatorname{bitlength}(n)-1+v_2(C(n))\ge1.
\]

The representation-sensitive rank solves the administrative problem, but
the odd rule replenishes its finite budget. Any proposed full-system
interpretation must compensate for this increase or move to justified
checkpoints.

## 5. A stronger obstruction to count-based ordinal proposals

The plan's two-step collision L0R->LtR->L2R excludes every strictly
decreasing function of (d,i,b), regardless of its ordinal range.

The following checked four-step path excludes a richer feature set:

\[
\texttt{LttfR}\to\texttt{LttR}\to\texttt{Lt2R}
\to\texttt{L2tR}\to\texttt{LfttR}.
\]

The decoded values are 14, 7, 11, 11, 11. Both endpoints contain one L,
one R, one f, two t, no ternary digits, and zero inversions. Therefore no
function of **all seven symbol frequencies plus i** can strictly decrease
on every full-system step. Distinguishing the ternary digit values is still
insufficient. A larger ordinal cannot repair equal feature descriptions
at the endpoints of a nonempty rewrite path.

This statement concerns strict stepwise rankings in that precise template.
It does not exclude richer positional data, a weak/strict argument with
its own progress theorem, or a checkpoint construction.

The rule engine also confirms that no two left sides overlap: initial
symbols lie in {L,f,t} and final symbols in {0,1,2,R}, disjoint sets.
Disjoint redexes commute, yielding the diamond property and equal lengths
of maximal normalizing derivations whenever a normal form is reachable.
The component report proves this explicitly and reproduces the published
canonical-to-all-strings transfer by decomposing strings at their L/R
markers. No schedule restriction is silently substituted for full rewriting.

## 6. Combining the two routes below omega cubed

An augmented state contains a checked certificate, an original anchor a>1,
the number r of remaining arithmetic steps in that certificate, and a legal
mixed-base word w. If k is the certificate length, its invariant is

\[
\operatorname{decode}(w)=C^{k-r}(a).
\]

The executable implementation verifies the invariant using the finite
affine prefix, always at the original anchor. Define

\[
\boxed{\Phi(a,r,w)=\omega^2a+\omega r+A(w)<\omega^3.}
\]

| Transition | Why Phi decreases |
|---|---|
| Administrative rewrite | A decreases by one; the other coefficients are fixed |
| Arithmetic rewrite while r>0 | r decreases by one, allowing any finite increase of A |
| Renewal after r=0 | The certificate proves the decoded endpoint m<a; a new certificate makes m the new anchor |

The raw integer may increase inside a block. The endpoint comparison is
always with its original anchor. Certificate lengths can be unbounded;
the omega coefficient handles their finite budgets. Reaching 1 terminates
the machine immediately, even with an unused suffix in the certificate.

**Unconditional result:** this annotated transition relation is well-founded,
because every permitted transition lowers Phi. It may stop at an input
for which the chosen selector has no certificate.

**Conditional progress theorem:** if an independently total selector supplies
an accepted certificate at every nonterminal anchor, the machine cannot
stop except at 1. A nonterminal legal word with no administrative redex is
binary and has a dynamic redex; infinite administrative delay is excluded
by A. Well-foundedness then proves Collatz.

The missing selector coverage is equivalent to universal first descent.
The construction exposes this assumption; it does not discharge it.
Computing certificates by an unbounded run until termination would simply
move the conjecture into the selector's totality proof.

The included no-orbit-search selector is total as an algorithm but partial
as a source of successful certificates. It covers the explicit families
above and reports a coverage gap elsewhere. Examples:

| Start | Outcome with the symbolic-family selector |
|---:|---|
| 2, 3, 15, 23 | Reaches 1 through checked blocks |
| 7, 27 | Reports an immediate coverage gap |
| 95 | Makes certified progress, then reports a gap at 91 |

A separate bounded-search selector completes the example 27. That is a
finite experiment, not an independent global-coverage theorem. An additional
review checked early arrival at 1 with certificate steps still remaining,
membership/lower-bound validation, and renewal below the original anchor.

## 7. What the ordinal calibrations establish

On the ordinary stopped Collatz basin B, the exact relation rank is the
finite first hitting time. The powers of two supply all finite ranks, so
the basin height is omega. This theorem says nothing about whether B is
the whole positive carrier.

In the plan's expanded computation, an occurrence of rank k>0 can create
arbitrarily many occurrences of rank k-1; a rank-zero occurrence can be
erased. The exact rank is

\[
P(M)=\sum_{k\text{ decreasing}}\omega^k m_k.
\]

Every move decreases its highest affected coefficient. Exactness follows
by removing a rank-zero occurrence for successor cases and by replacing
an occurrence of the least positive occupied rank with successively more
lower-rank copies for limit cases. Those children are cofinal below P(M).
Every finite Cantor polynomial occurs, and the root that chooses an
arbitrary starting multiset has rank omega^omega. On all positive Collatz
inputs, existence of this well-founded root remains equivalent to Collatz.

A useful control restricts each replacement to at most c copies. Define
w_0=1 and w_(k+1)=1+c*w_k. Then the exact rank is the natural number
sum w_k over pending occurrences. This is proved and checked independently
against small transition graphs. It isolates the effect of unbounded
copying on the ordinal rank.

More generally, every state of a well-founded, finitely branching relation
has natural rank: induct on the relation and take the finite maximum of
successor ranks plus one. The ten-rule string system has global height
exactly omega. A convenient certificate can still have a much larger range.

Thus **intrinsic transition rank**, **the range of a termination
interpretation**, and **proof-theoretic strength** must be kept distinct.
Neither the omega^omega copying construction nor the omega^3 checkpoint
machine identifies a proof-theoretic ordinal for classical Collatz.

## 8. Executed evidence and its limits

The combined Python driver runs 22 test groups and three reproducible
experiment programs, with no third-party package dependencies. The source
bundle contains the command receipt, individual logs, exact JSON results,
and negative witnesses.

| Check | Executed result |
|---|---|
| Arithmetic inputs 2 through 100,000 | 99,999 accepted individual first-descent certificates |
| Largest first descent in that range | 135 shortcut steps, at 35,655 |
| Depth-20 symbolic residue cover | 1,021,248 of 1,048,576 residue cylinders covered |
| Exact covered density | 15,957/16,384 = 0.97393798828125 |
| Depth-20 unresolved cylinders | 27,328, including the all-odd cylinder |
| Rewrite words through five interior digits | 3,906 legal words and 7,421 applicable rewrites checked |
| Full rewrite runs | Starts 1 through 200 under leftmost and rightmost schedules |
| Example 27 | 367 rewrites and 70 shortcut arithmetic steps |
| Largest rewrite count in that finite range | 407, at 171 |

The residue-cover count proves descent for the accepted entire classes,
because each class has a symbolic inequality. It does not show every
positive integer lies in a closed class. The all-odd obstruction persists:
for n=2^h-1, the first h shortcut steps are increasing odd steps. Hence no
finite bound on block length, and no finite list of such descent
certificates, can cover all inputs.

These modest finite ranges validate the implementations and reproduce the
proof examples. They are not proposed as numerical progress beyond existing
large Collatz verification projects.

## 9. Milestone assessment and the next mathematical obligation

| Plan milestone | Status after this execution |
|---|---|
| 1. Model the dynamics | Internal definitions, equivalences, basins, histories, and power-of-two first-hit calibration kernel checked |
| 2. Exercise Chapter 2 ranks | Exact mathematical rank arguments and executable countdown/CNF controls; full internal rank-graph formalization pending |
| 3. Certify parity classes | Checker, soundness/pointwise completeness proofs, unbounded family, and reproducible experiments complete; internal checker theorem pending |
| 4. Certify rewrite subsystems | All-context checker, simulation/transfer proofs, stronger finite ranks, exact costs, and counterexamples complete; Lean formalization pending |
| 5. Search for a transferable measure | Met the plan's symbolic-improvement criterion; omega^3 integration exposes its precise missing coverage clause |
| 6. Global closure | Not achieved |

The next substantive research target is a rule for unresolved obligations
that has both independent totality and a well-founded progress argument on
every original input. It must handle cases such as 7 and 27 without relying
on a fixed block-depth bound, and it must compare transported obligations
with their original descent target. A larger ordinal should be introduced
only when a concrete rule on these richer obligations requires it.

The existing infrastructure now supports testing such rules precisely:
arithmetic proposals can be checked on full residue classes, rewrite
administration has an exact finite cost, feature-collision counterexamples
can reject inadequate templates, and the internal dynamics already has a
kernel-checked bridge from first descent to termination.

## References and provenance

1. Riho Terras, *A stopping time problem on the positive integers*, Acta
   Arithmetica 30 (1976), 241-252.
   https://doi.org/10.4064/aa-30-3-241-252 . Publisher record:
   https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/30/3/101028/a-stopping-time-problem-on-the-positive-integers .
2. Emre Yolcu, Scott Aaronson, Marijn J. H. Heule, *An Automated Approach to
   the Collatz Conjecture*, Journal of Automated Reasoning 67, article 15
   (2023). https://doi.org/10.1007/s10817-022-09658-8 . Author-hosted full text:
   https://emreyolcu.com/research/rewriting-collatz.pdf . The earlier CADE
   version contains the canonical-to-all-strings block argument:
   https://link.springer.com/chapter/10.1007/978-3-030-79876-5_27 .
3. Jech Set Theory Formal Companion, inspected and built at the pinned
   revision supplied in the plan:
   https://github.com/vkuncak/jech-formal/tree/d1e620e5f5ba43c73579f1689542a2fde6886944 .
4. The user-supplied *Ordinal descent for the Collatz conjecture* plan,
   dated 6 December 2026, supplied the baseline constructions, eleven ASCII
   rewrite rules, milestone criteria, and rank-calibration targets.

The current results do not depend on unverified matrix-barrier preprints
or on any assumed Goodstein/fusible transfer to Collatz. Detailed derivations
for the improvements are supplied in the component reports rather than
attributed to those analogies.
