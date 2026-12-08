# Collatz from the viewpoint of ordinals: research through cycle 6

Date: 6 December 2026. This report consolidates the executed research in
cycles 1–6. Previous reports, source files, and execution receipts remain
available. Statements below distinguish paper proofs, executable checks,
and kernel-checked internal theorems.

## Outcome and exact scope

The four original structural obligations have now been met for an explicit
recursive certificate system and growing infinite families: retain the
original descent target, preserve every arithmetic guard, accommodate
finite valuation resets, and make recursive dependencies decrease without
assuming Collatz. The call relation has an internal, kernel-checked rank
below omega squared. An adaptive parser derives successful recursive tiers
directly from its input on a proved grammar.

**Universal coverage remains unproved.** A selector that always returns a
certificate or a gap is total, but it does not establish that every input
gets a certificate. The frozen hierarchy is strictly incomplete at every
fixed finite level. The adaptive grammar covers classes requiring
arbitrarily high levels, while an explicit reset family remains outside
that grammar. These distinctions are part of the results, not omitted
premises.

The newest arithmetic improvement replaces a conservative terminal-run
threshold of 59 by the sharp threshold 3. Its proof uses a complete audit
of the finite source bank and a two-way parity-prefix incompatibility
argument. It yields the least new grammar input outside the retained
level-three selector, 23,379,963, with exact minimum level five, and a
rigorously quantified density gain. [Cycle-6 arithmetic proof](collatz_ordinal/sharpened_families/RESULTS.md)

## 1. Conventions and the four obligations

We use the shortcut map

\[
C(n)=\begin{cases}n/2&n\text{ even},\\(3n+1)/2&n\text{ odd}.\end{cases}
\]

Executions stop at 1. A first-descent certificate for n>1 supplies a
positive finite number of actual steps reaching an integer below n.
Unrestricted affine word identities are used with the explicit convention
that an earlier visit to 1 has already supplied descent. Universal
first descent would imply universal termination by strong induction on n.
No argument below assumes universal first descent.

| Obligation | Established contract | Remaining global question |
|---|---|---|
| Original target | A recursive drain retains its initial n; it may compose several locally descending sources before closing n | Does a suitable source chain exist for every input? |
| Guards | Residues, least eligible inputs, lower bounds, actual parity words, and maximal-phase endpoint bits are retained and independently checked | Complete formal refinement of the executable record format |
| Resets | A new finite phase size or valuation may be arbitrarily large when a higher rank component decreases | Coverage through arbitrary sequences of unresolved resets |
| Dependencies | Source lookup decreases a tier; continuing drains decrease their integer checkpoint; grammar parsing consumes a proved finite budget | A universally successful input-derived tier or another coverage theorem |

The mechanism succeeds because these are separate obligations. A smaller
source endpoint is sufficient for the local drain counter, while the
original target is a distinct condition that must still be checked.

## 2. The guarded recursive selector hierarchy

### The base is fixed

S_0 is the unchanged cycle-3 structural selector with its bounded fallback
disabled. It includes the earlier elementary and pumped families, two
actual-phase pullbacks, 58 proper suffix certificates from the 27-source
word, and one actual maximal phase followed by a lookup in a finite direct
source grammar. Every hierarchy comparison in this report uses exactly
that base. Adding the new direct families to S_0 would change the
comparison and invalidate the stated meaning of minimum tier.

For r>0, S_r first inherits any S_(r-1) certificate for n. Otherwise it
computes the actual maximal odd run and subsequent maximal even run in
closed arithmetic. The resulting checkpoint may be larger than n. A drain
then repeatedly asks the lower selector S_(r-1) for a source at its current
checkpoint y, keeping n unchanged.

A supplied finite source word is replayed only for its known finite
length, and is clipped at its first visit below n. If it ends at z with
n<=z<y, the drain continues. If the source selector reports a gap, the
drain reports a gap. No loop searches indefinitely for an assumed descent.
[Implementation and proof](collatz_ordinal/repeated_transfer/RESULTS.md)

### Why each tier is independently total

The typed call ranks are

\[
\rho(R(r,n))=\omega(2r+1)+n,
\qquad
\rho(D(r,N,y))=\omega(2r)+y.
\]

All ranks are below omega squared. Inheritance lowers the tier; setup
lowers the ordinal stage even if the new finite y is arbitrarily large;
a source lookup lowers the tier; a continuing drain lowers its current
integer. These are ranks of recursive dependencies. Returning from a
function is not required to lower the same displayed rank.

For a fixed tier and initial drain value y_0>=n, a direct finite bound is
y_0-n+1 source calls before success or a gap. The ordinal formulation
organizes both levels of dependence without requiring a uniform bound on
the setup reset. A stack implementation avoids using the host language's
recursion limit as a mathematical bound.

### The hierarchy is strictly incomplete at every fixed level

Let A_r be the accepted input set of S_r. The selector functions themselves
are total. The accepted sets satisfy A_r subset A_(r+1).

Cycle 4 constructed entire guarded classes with exact minimum tier t+1
for every finite t, using

\[
(110)^t1^h0(10)^{2h},\qquad h\ge\max(59,t).
\]

Thus every fixed finite tier misses inputs that a later tier certifies.
Cycle 6 substantially broadens the separating classes below.

There is also relative completeness: if n has a supplied T-step witness
to first descent, S_T accepts n. The proof inducts on a known finite
witness and uses clipping to avoid skipping an earlier crossing of the
original target. Consequently the union of all A_r equals the set of
inputs with first descent. This equality supplies no terminating search
for a successful tier on an arbitrary input, and that union has not been
proved to contain every integer greater than one.

## 3. Exact guards survive recursive transport

A parity word of length k has a unique cylinder modulo 2^k and an affine
action

\[
F(n)=\frac{3^s n+b}{2^k}.
\]

An accepted certificate also carries a lower bound and its least eligible
representative. It must prove strict descent there with a contracting
slope. Monotonicity then proves descent on the entire guarded class.

For a prefix with action (An+b)/2^k, pulling back a source condition
x congruent to c modulo 2^d gives

\[
n\equiv A^{-1}(2^kc-b)\pmod{2^{k+d}},
\]

and a source lower bound x>=u gives

\[
n\ge\left\lceil\frac{2^ku-b}{A}\right\rceil.
\]

The compiler intersects these guards exactly. A public witness checker
also verifies that the supplied source actually comes from the claimed
lower-level selector; arithmetic validity alone does not establish
membership in that specific hierarchy.

Preserving a word's k parity tests and preserving the parity at its
endpoint are different requirements. Exact maximality of an even run
needs the additional endpoint bit. A regression example uses n=3: a
depth-five class can preserve the clipped descent word while allowing the
full maximal phase to change at another class member; depth six preserves
the required phase. This is why recursive class lifting retains the full
phase's endpoint precision even when the returned word is clipped earlier.
[Guard compiler](collatz_ordinal/recursive_dependencies/REPORT.md)

## 4. Arbitrary expanding phase lists and the sharp threshold

For a finite list a=(a_1,...,a_t), with a_i>=2, put

\[
A=\sum_i a_i,\qquad
\Lambda=\frac{3^A}{2^{A+t}},\qquad
W_{\mathbf a,h}=\left(\prod_i1^{a_i}0\right)1^h0(10)^{2h}.
\]

The sharpened parameter conditions are

\[
\boxed{h\ge3,\qquad 3^{A+3h}<2^{A+t+5h}.}
\]

Every positive input in the word's exact cylinder has descent below its
original value and has exact minimum frozen-hierarchy tier t+1. The
returned hierarchy certificate is a prefix of the displayed word.

### Original-target closure

A phase P_a=1^a0 acts as

\[
F_a(x)=\lambda_a x+\lambda_a-\tfrac12,
\qquad\lambda_a=3^a/2^{a+1}>1.
\]

Although different phases have different fixed-point shifts, the common
bound

\[
F_a(x)+5\le\lambda_a(x+5)
\]

holds for every a>=2. Thus the checkpoint x before the final h phase
satisfies x+5<=Lambda(n+5).

The terminal tail begins at u=1+4^(2h)b with b>=1. Its guarded source
10 transforms (r,b) into (r-1,3b). The finite r counter decreases while b
can grow. The complete endpoint is

\[
z=\tfrac12(27/32)^h(x+1)+1-\tfrac32(3/4)^{2h}.
\]

The exact amplitude inequality gives z<(n+7)/2<=n. Every family input is
at least seven, as its initial parity guards show. This proves descent
below the retained n, not merely below the enlarged checkpoint u.

### Why three suffices, and two does not

The complete frozen-bank audit gives 58 suffix words, 36 beginning odd.
Every odd-starting bank word ends in 00; no bank word contains 10101010.
Every new family word avoids 00 and contains that alternating block.
Neither word can therefore be a prefix of the other. Since intersecting
parity cylinders must have prefix-compatible words, their entire
cylinders are disjoint. This argument also excludes bank words longer
than a new short family word.

The other base patterns are excluded by the actual next odd-run length
and even-run length. At a terminal h>=3 phase, one following 10 source
still has expanding composite slope 3^(h+1)/2^(h+3)>1. The pumped seed's
small edge case h=5 is separated by the prefixes 1111101011 and 1111101010.
These exclusions cover the whole unchanged S_0 grammar.

At h=2 the family instead has prefix 11010, an existing base certificate
with endpoint (27n+23)/32<n for the eligible inputs. The entire h=2
terminal class is already accepted at level zero. Thus three is sharp
for this exact minimum-tier statement.

The induction on t now has both parts: lower tiers cannot start the
necessary source drain, while tier t+1 obtains a suffix certificate.
If that suffix has not yet crossed the parent's original target, a proper
remaining tail checkpoint is still 1 modulo 4 and supports another known
10 source. The proved final endpoint ensures success within the finite
tail. [Full theorem and base exclusion](collatz_ordinal/sharpened_families/RESULTS.md)

## 5. Adaptive selection without searching levels

For an admitted input, the terminal guard and amplitude inequality imply

\[
n+5>2\cdot9^h,\qquad t<2h,\qquad
A+t<6h<2\operatorname{bitlength}(n+5).
\]

The parser initializes the last quantity as a budget from the original
input. It computes each actual phase by valuation and closed arithmetic,
checks its one-even-step guard, and consumes a_i+1 budget units. Every
continuing edge decreases the remaining natural budget by at least three.
The first subsequent odd run of length one delimits the final phase.
Every admitted input is found within the proved budget; other inputs
return explicit gaps.

The successful level t+1 is strictly below bitlength(n) on this grammar.
The public selector tries the parser and otherwise returns the unchanged
S_3 result. Its accepted set is exactly A_3 union G, where G is the
sharpened grammar. It preserves all earlier adaptive successes and accepts
explicit classes requiring arbitrarily high original tiers. This does not
assert that it contains every higher tier's whole accepted set.

The same families have acyclic compressed programs with phase,
composition, and repetition nodes. Every dependency points to an earlier
node. Exact affine summaries and odd-multiplier divisibility prove all
intermediate guards without expanding the full parity word. Six nodes
can represent a checked 6,401-step example. The large exact integers still
carry their ordinary bit cost; structural compression does not imply
constant-cost checking. [Parser, compiler, and density proof](collatz_ordinal/sharpened_dependencies/REPORT.md)

## 6. Coverage accounting and finite evidence

The least sharpened-grammar input outside A_3 is

\[
23{,}379{,}963,
\qquad \mathbf a=(2,2,2,2),\quad h=3.
\]

Its exact tier is five. The hierarchy reaches 19,995,985 in 24 shortcut
steps; the complete displayed 28-step family word ends at 11,247,742.
Minimality within this grammar follows from enumerating 63 parameter
families with h=3,...,7 and using n+5>2*9^h to exclude all h>=8 from
improving the candidate. This is not the least general S_3 gap; that is
already 703 in the recorded finite audit.

Distinct grammar words are prefix-free. Every omitted word beyond a
length cutoff K has a no-00 prefix of length K. A finite union of such
prefix cylinders has density at most (3/4)^floor(K/2), tending to zero.
This proves existence of the grammar's natural density and justifies the
countable cylinder sum.

Exact ordered-composition counts and rational remainder bounds give

\[
d(G)\approx1.8039133003732842\times10^{-5},
\qquad
d(G\setminus A_3)\approx3.4669615799120780\times10^{-8}.
\]

The latter set consists exactly of classes with t>=3. The gain over the
cycle-5 public selector is a finite exact rational sum, restricted to
3<=h<=58 and t>=3. No density of A_3 itself is assumed. Exact fractions
and outward-rounded enclosures are recorded in the component results.

The earlier hierarchy audit on n=2,...,100000 accepted cumulatively
93,236, 97,326, 98,927, and 99,546 inputs at tiers zero through three.
Its 453 remaining tier-three gaps are finite experimental outcomes, not
a density theorem. The separate integrated S_3 machine replay recorded
10,226 events across 34 schedules, with 30 runs reaching one and four
explicit gaps. [Cycle-4 evidence](CHECKPOINT_CYCLE4.md)

## 7. What is actually kernel checked

The formal developments use the pinned Jech companion and Lean 4.36.0.
Their mathematical states, naturals, finite words, functions, and ordinals
are internal to the set universe V, with an explicit SetTheory V
hypothesis. The reported kernel axioms are propext, Classical.choice,
and Quot.sound. The documented upstream bootstrap boundary remains part
of the assumptions. These facts are recorded in each receipt.

Through cycle 6 there are 259 audited public declarations: 205 theorems
and 54 definitions. Important interfaces now include:

- Internal terminating-basin rank and height exactly omega; conditional
  checkpoint transfer; finite arithmetic and affine composition soundness.
- A constructed internal finite parity-word evaluator and coefficient
  graph, with actual guarded execution semantics.
- Fixed-anchor selector drains returning original-target descent or a
  reachable unresolved gap.
- Dyadic progression guard transfer: if m>0, C^k(m)<m, k<=d, and
  n=m+2^d q, then C^k(n)<n. All k prefix parity tests transfer; preserving
  endpoint parity requires the extra bit k<d.
- An actual internal total rank graph on typed resolve/drain invocations
  into omega squared, an internal dependency graph containing all four
  call schemes, and well-foundedness of that graph.

The last graph permits arbitrary positive setup resets and even unused
drain states. This structural overapproximation strengthens its
independence from arithmetic coverage. It does not identify every
concrete Python transition with an internal edge. The exact executable
residue representation and complete checker acceptance predicate also
remain to be formally refined. [Cycle-5 guard theorem](collatz_ordinal/formal_cycle5/FORMAL_RESULTS_CYCLE5.md)
[Cycle-6 graph theorem](collatz_ordinal/formal_cycle6/FORMAL_RESULTS_CYCLE6.md)

## 8. Ordinal interpretation and barriers that remain in force

The constructed dependency rank shows how finite resets can be absorbed
by a decreasing ordinal stage. It does not show that large ordinals are
necessary for Collatz. The earlier terminating basin has intrinsic height
omega, and for each fixed independently total partial selector the
certificate-execution machine already has a natural-valued flattening.
Strict separation of syntactic selector tiers is not a proof-theoretic
lower bound and does not establish optimality of omega squared.

Several negative results prevent reintroducing a missing premise:

- A common fixed-point shift yields a shared valuation countdown for a
  compatible dictionary of expanding blocks. Distinct centres can reset
  that valuation at equal-valuation cancellation; arbitrary resets occur.
- Every fixed finite feature list of polynomial valuations, together
  with fixed dyadic residue and bit length, admits an increasing actual
  segment on which all these features agree. A rank depending only on
  those features cannot decrease at every shortcut step. This does not
  exclude history-dependent or checkpoint-based ranks.
- The reset family n_j=(2^(6j+2)-13)/9 remains outside the sharpened raw
  grammar for every j>=1. Its candidate tail has valuation
  2+v_2(3j-1), below the required 4(6j-1). Some members are accepted by
  S_3; family nonmembership is not evidence of divergence.

The earlier proofs and their precise hypotheses are preserved in the
[cycle-3 report](Collatz_Ordinal_Cycle3_Report.md) and component reports.
No claim of priority in the research literature is made.

## 9. Verification, next work, and handoff

| Cycle | New Python test groups | New audited Lean declarations |
|---|---:|---:|
| 1 | 22 | 92 |
| 2 | 22 | 42 |
| 3 | 22 | 21 |
| 4 | 25 | 42 |
| 5 | 13 | 22 |
| 6 | 14 | 40 |
| Total | 118 | 259 |

Every completed cycle has exact commands, execution logs, source/result
hashes, and its own formal receipt. The cycle-6 replay preserved the
previous recorded Python artifacts; its formal replay preserved all 65
hashes recorded by formal cycles 1–5. Reproduction instructions are in
[README.md](README.md). Tests support the implementations; parameter-wide
claims rely on the written proofs and, where specified, the Lean kernel.

The next planned arithmetic step is to replace the fixed tail length 2h
by an independently justified variable terminal ladder, using actual
original-target descent and a proved input-size bound. The next formal
step connects normalized dyadic residue/cutoff data to the already
checked progression interface. Both are scoped advances; the principal
open obligation remains universal coverage or another independently
justified global progress theorem. The complete revised priorities and
acceptance criteria are in [the revised plan](Collatz_Ordinal_Revised_Plan.md).
