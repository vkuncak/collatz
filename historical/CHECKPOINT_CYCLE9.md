# Cycle 9 checkpoint: a second burst after a failed tail

Date: 6 December 2026. This milestone extends the public certificate
selector beyond its first insufficient contracting tail and formalizes
the conditional arithmetic bridge to the natural call rank.

## Complete recognition of an explicitly larger language

Write P_a=1^a0, with a>=2, for an expanding phase with one even step,
and T_q=(10)^q, q>=1, for a compatible contracting tail. The new
language permits at most two bursts, each a nonempty phase list followed
by a tail. Every final comparison retains the original input n.

The constructor computes the full affine word and its exact strict
cutoff. The greedy recognizer takes maximal tails, returns an earlier
success when possible, and otherwise continues through one further
burst. Its fallback preserves the entire previous public selector.

If ell counts expanding-phase bits and Q counts all tail pairs,
successful descent implies 2ell<15Q. Each tail entry u and endpoint x
satisfy u^3<x^4. Across two bursts, with final endpoint below n, this
gives 3^(3Q)<n^7. Using 3^12>2^19 and B=bit_length(n), one obtains

\[
K=\ell+2Q<14B.
\]

The parser charges the full word to this original-input budget and
returns an explicit gap when its grammar ends or the budget is exhausted.
Its termination and grammar completeness do not assume Collatz.

## New coverage of complete infinite classes

The 24-bit word P_3T_1P_2P_2P_3T_4 certifies every input

\[
n\equiv9{,}709{,}639\pmod{2^{24}}.
\]

The exact cutoff is 18, and the least member reaches 8,304,283 in 24
shortcut steps. The first burst is (81n+73)/64>n. The whole class has
exact frozen minimum tier four, so both the previous raw grammar and
its S_3 fallback fail throughout this class. The maximal-tail parser
may produce longer certificates on some lifts; the 24-bit uniform
certificate is independently valid. Global minimality of this new
example is not claimed.

A second family is

\[
V_{t,h}=(110)^t1^h0\;10\;110\;(10)^{2h},
\qquad h\ge\max(3,t).
\]

Every class member has exact frozen minimum tier t+1. The first maximal
tail has one pair and remains above the original input. When h>=8,
even h pairs of the second tail still do not close that input. Thus
required second-tail work is unbounded. The h=5 pumped-seed exclusion
has been rechecked at the correct bit 13.

For t>=3 and h>=t these classes are all new public successes. Their
exact natural density is 1/(7905*2^17). They are disjoint from the
24-bit class above, giving a rigorous lower bound on the lower natural
density of all new successes:

\[
\frac{8033}{132623892480}.
\]

This is a lower bound from proved subfamilies, not an asserted density
for the whole new selector. Existence of the subfamily's natural density
is proved by cylinder counting with O((log X)^2) contributing parameter
classes below X.

## The remaining structural obstruction

For n_j=(2^(6j+2)-13)/9 and every even j, the first maximal tail remains
above the original target but ends at the even value (3^(6j)-1)/8,
whose exact valuation is v_2(j). No further burst of the admitted form
can start. This excludes these inputs from every pure-burst grammar,
regardless of its finite burst count. An even connector needs a new
guard and recognition-bound argument.

The statement is about the raw grammar. In particular j=2 gives n=1819,
which the S_3 fallback already accepts. No public-gap or divergence
conclusion is inferred from raw-language nonmembership.

## New kernel-checked phase implication

The new internal finite-arithmetic theorem proves

\[
h,a>0,\quad n\ge2,\quad n+1=2^h a,\quad
2y+1\le3^h a\quad\Longrightarrow\quad y<n^2.
\]

Separate interfaces cover n>=3, an exact first-even identity, and further
reduced endpoints. With a positive endpoint, the supplied phase data
produce an actual bounded setup edge and strict decrease of the cycle-8
natural call rank.

This is a conditional closed-phase theorem. It does not extract h,a or
derive the supplied identities from a maximal-phase implementation.
That internal phase construction and concrete Python refinement remain
separate next obligations. The two-burst coverage proof is not claimed
as kernel checked.

## Verification

`python3 verify_cycle9.py` passes 15 new test groups and two experiment
jobs, preserving the recorded cycle-8 sources and results. Two independent
constructors agree on guards and affine data. Checks include class lifts,
exact special-family tiers, retained-target failures, maximal-tail
extensions, negative controls, and preservation of earlier successes.
A fixed scan from 2 through 5000 finds no new public success; it is
recorded as finite evidence only.

The full pinned Lean replay passes 15 new theorems, with all 15 public
roots representation-audited. The only reported kernel axioms remain
propext, Classical.choice, and Quot.sound under the explicit ambient
SetTheory V hypothesis and documented bootstrap assumptions. All 120
hashes recorded by formal cycles 1–8 are preserved.

Cumulative totals: 165 Python test groups and 370 audited Lean public
declarations, comprising 302 theorems and 68 definitions.

Component reports:

- [Parser and class proofs](collatz_ordinal/two_burst/REPORT.md)
- [Independent arithmetic](collatz_ordinal/two_burst_arithmetic/RESULTS.md)
- [Independent peer review](collatz_ordinal/formal_cycle9/PEER_REVIEW_TWO_BURST.md)
- [Internal phase implication](collatz_ordinal/formal_cycle9/FORMAL_RESULTS_CYCLE9.md)

The current report and revised plan distinguish this completed checkpoint
from active cycle-10 work on finite burst counts and internal phase
construction. Universal Collatz coverage remains unproved.
