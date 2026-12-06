# Cycle 5 checkpoint: input-derived tiers and class-wide guards

Date: 6 December 2026. This checkpoint extends the preserved cycle-4 results.
It contains parameter-uniform paper proofs, independently implemented exact
Python checks, and separately audited Lean theorems. It does not establish
universal Collatz termination or a proof-theoretic lower bound.

## 1. An independently total adaptive selector

Let the shortcut map be C(n)=n/2 on even inputs and C(n)=(3n+1)/2 on odd
inputs. Executions stop at 1. Write P_a for the parity block 1^a0.
For any finite list a=(a_1,...,a_t), with each a_i at least two, define

\[
A=\sum_i a_i,\qquad \Lambda=3^A/2^{A+t},\qquad
W_{\mathbf a,h}=P_{a_1}\cdots P_{a_t}\,1^h0(10)^{2h}.
\]

The cycle-5 grammar requires

\[
h\ge59,\qquad 3^{A+3h}<2^{A+t+5h}.
\]

Every positive integer in the word's unique parity cylinder has a checked
descent below its original input. Relative to the unchanged cycle-3 base
selector S_0 and the cycle-4 hierarchy S_r, **the exact minimum successful
tier is t+1**. This holds on the entire cylinder, including all its large
representatives. It permits arbitrary lists of different expanding phases.

The common estimate

\[
F_{P_a}(x)+5\le \frac{3^a}{2^{a+1}}(x+5)
\]

propagates the original target through the preliminary phase list. The
terminal tail has entry 1+4^(2h)b, with b positive, and each guarded source
10 transforms (r,b) into (r-1,3b). The finite counter decreases even while
b grows. The complete endpoint satisfies z<(n+7)/2<=n. The source's local
descent is never substituted for descent below the retained original n.

The exact-tier proof excludes every component of the frozen S_0 grammar,
including both phase pullbacks, every proper suffix in the 27-source bank,
and the finite direct grammar used by the one-phase transfer. It then
inducts on the preliminary list. Removing an expanding preliminary phase
preserves the amplitude budget. Lower tiers fail at their first required
source; the claimed tier succeeds through a prefix of the guarded word.
This is a theorem about this particular frozen hierarchy, not a lower
bound on other algorithms.

## 2. Parsing has a bound derived from the original input

On an admitted input n, the exact terminal guard and amplitude budget give

\[
n+5>2\cdot9^h,\qquad t<2h,\qquad A+t<6h<2\operatorname{bitlength}(n+5).
\]

The parser therefore initializes a finite budget from n itself. It computes
each actual phase by valuation and a closed affine formula, checks that
there is exactly one even step, and consumes the phase's parity length.
Every continuing parser transition decreases its remaining natural budget
by at least three. It returns a recognized family or an explicit gap for
every positive input. For recognized inputs it returns tier t+1, which is
strictly less than bitlength(n).

The public adaptive selector first recognizes this grammar and otherwise
uses the unchanged, independently total S_3. Its acceptance set is exactly
the union of the grammar and A_3, where A_r is the accepted set of S_r.
It consequently preserves every previous S_3 success and accepts explicit
classes requiring arbitrarily high tiers of the frozen hierarchy. This
does not establish that it contains all of A_r for every r.

## 3. Compressed proof programs retain exact arithmetic guards

The independent compiler represents phases, chronological composition,
and repetition as a finite acyclic program. Every child index is smaller
than its parent index. Its checker derives the exact affine summary,
residue, least eligible representative, and original-target inequality
without expanding a repetition into its parity steps.

For a summary (Ax+b)/d, its r-fold repetition has offset

\[
b\frac{A^r-d^r}{A-d}.
\]

The identity case is handled separately. Endpoint integrality forces all
intermediate guards: reduction modulo an inner denominator works because
every outer numerator multiplier is odd. This gives a structural proof
that the final dyadic guard is the actual parity guard.

A checked example uses six program nodes to represent 6,401 shortcut
steps. This compresses repeated proof structure; its exact arithmetic
constants still have thousands of bits. No constant arithmetic cost or
global completeness follows from the compression.

## 4. The guard-transfer bridge is now kernel checked

Cycle 5 adds two internal Lean modules. For internal naturals, the
development proves parity stability throughout a dyadic progression and
then proves

\[
m>0,\quad C^k(m)<m,\quad k\le d,\quad n=m+2^d q
\quad\Longrightarrow\quad C^k(n)<n.
\]

All indices, lengths, inputs, and arithmetic in this statement belong to
the internal set universe. A representative's k parity tests require
k<=d; preserving the additional parity at its endpoint requires k<d.
This precisely distinguishes finite-word guards from an exact maximal
phase's endpoint guard.

The class presentation is a nonnegative progression from its least member.
The executable residue syntax, computation of a least representative, and
full Python acceptance predicate are not yet formally refined to that
interface. The modules retain the explicit ambient SetTheory V hypothesis
and the documented upstream bootstrap boundary.

## 5. Scope and explicit remaining gaps

The raw grammar excludes every reset-index input

\[
n_j=(2^{6j+2}-13)/9,\qquad j\ge1.
\]

Its first two odd-run lengths are 2 and 6j-1. At the second checkpoint the
required terminal valuation fails, and the next odd run has length one,
which ends the preliminary grammar. Some members, including 27, 1819,
and 116507, are nevertheless accepted by the inherited S_3 fallback.
Grammar exclusion is not a claim about divergent Collatz orbits.

The grammar is prefix-free. A finite parity-prefix cover for its omitted
long words has density at most (3/4)^floor(K/2), which tends to zero.
This justifies a natural density equal to the sum of disjoint cylinder
weights. With the conservative h>=59 condition, its total density is at
most (128/93)2^-296; the increment beyond A_3 is at most (2/93)2^-296.
These bounds quantify a sparse structural extension. They are not global
density estimates for Collatz first descent.

Universal coverage still requires a new theorem: every positive input must
admit a justified certificate or an independently total sufficient tier.
The current adaptive bound applies only to its recognized grammar.

## 6. Verification and files

The combined replay `python3 verify_cycle5.py` passed all **13 new test
groups** and both experiment jobs. Cumulative recorded Python groups:
**104**. The previous cycle's recorded Python source and result hashes
remain unchanged. The two independent implementations were cross-reviewed.

The Lean replay passed **22 new public declarations**, comprising 21
theorems and one definition. All 22 were representation-audited. The
reported kernel axioms are only propext, Classical.choice, and Quot.sound;
all 50 hashes recorded by the preceding four formal cycles were preserved.
Cumulative audited Lean declarations through this checkpoint: **219**
(178 theorems and 41 definitions).

| Location | Deliverable |
|---|---|
| `collatz_ordinal/adaptive_families/RESULTS.md` | Uniform family, exact-tier proof, reset obstruction, and density argument |
| `collatz_ordinal/adaptive_dependencies/REPORT.md` | Bounded parser, compressed checker, and exact scope |
| `collatz_ordinal/formal_cycle5/FORMAL_RESULTS_CYCLE5.md` | Internal progression guards, class descent, replay, and limits |
| `verification_cycle5/python_receipt.json` | Exact commands, test counts, source/result hashes, and logs |

The next cycle investigates whether the finite suffix-bank exclusion can
remove the conservative h>=59 restriction. Its conclusions will be recorded
separately after independent review and verification.
