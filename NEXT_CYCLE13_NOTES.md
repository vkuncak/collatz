# Next research task: multiple guarded even connectors

Status: an independently reviewed paper length lemma and proposed
grammar, following the completed cycle-12 checkpoint. No cycle-13
implementation, uniform new coverage claim, or minimum-tier theorem
is included. Keep all completed cycle-12 source files frozen.

## 1. Proposed finite-tail grammar

Supply a positive finite cap R on alternating tails. The first tail
follows a nonempty list of expanding phases P_a, a>=2. Between tails,
permit a maximal even connector 0^(b_j), with each b_j<=B for the
ORIGINAL input bit length B. A missing connector has b_j=0 and requires
a new nonempty expanding list. After a positive connector, the next
expanding list may be empty before a nonempty tail.

Every continued tail must start above 1. A connector reaching 1
supplies immediate original-target success. Carry the exact prefix
lower bound for this stopped-execution guard into every family class.

A successful word may end at its last tail or after a final maximal
connector. Preserve the extra endpoint bit when it ends at a connector.
Every proper tail and connector should be maximal for canonical parsing.

The motivating reset subfamily j congruent to 6 modulo 32 needs a
second connector even after cycle 12 admits its second tail; the
endpoint after that new connector still exceeds the original target.
Admitting it is not yet a descent proof.

## 2. A weighted complete-word length lemma

Let R>=1 be the actual number of tails in a successful admitted word,
q_i their pair counts, Q=sum q_i, ell the total expanding-phase bits,
and b_j the connector lengths. Put t=4/3 and B=bitlength(n).

If the word ends at its R-th tail, b_R=0. If it ends after a final
connector, include its length b_R. Then

\[
K<
18(t^R-1)B+
\sum_{j=1}^{R}(18t^j+1)b_j.
\tag{1}
\]

All b_j may be zero except where the language requires a connector.
With each b_j<=B, a single bound covering both terminal forms is

\[
K<\bigl[90(t^R-1)+R\bigr]B.
\tag{2}
\]

If there is no terminal connector, the sharper uniform estimate is

\[
K<\bigl[72t^R+R-91\bigr]B.
\tag{3}
\]

These constants need not be integers. A future implementation can use
the ceiling of the exact rational expression as a finite budget.

### Slope inequality

Each expanding phase has positive offset and its multiplier cubed is
at least (9/8) to the power of its bit length. An empty expanding list
has multiplier one and contributes no phase bits. Full descent implies

\[
(9/8)^\ell<(4/3)^{3Q}2^{3c},
\qquad c=\sum b_j.
\]

As in cycles 11–12, the exact comparisons
(9/8)^5>(4/3)^2 and (9/8)^6>2 give

\[
2\ell<15Q+36c,\qquad
K=\ell+2Q+c<19Q/2+19c.
\tag{4}
\]

### Endpoint inequality

Let x_i be the i-th tail endpoint and u_i its entry. Nonterminal
actual tail guards give

\[
3^{q_i}<x_i,\qquad u_i^3<x_i^4.
\]

If v_i begins its expanding list, u_i>=v_i; equality is allowed
for an empty list. Between tails v_(i+1)=x_i/2^(b_i), hence

\[
x_i^3<2^{3b_i}x_{i+1}^4.
\]

For final-tail success, x_R<n. For terminal-connector success,
x_R<2^(b_R)n. Repeating these inequalities and adding logarithms gives

\[
\sum_{i=1}^{R}\log_2x_i
<
3(t^R-1)B+
3\sum_{j=1}^{R}(t^j-1)b_j.
\]

Since 3^Q<product x_i and log_2(3)>19/12, by 3^12>2^19,

\[
19Q<
36(t^R-1)B+
36\sum_{j=1}^{R}(t^j-1)b_j.
\]

Substituting in (4) proves (1). Summing the geometric coefficients
with b_j<=B proves (2); setting b_R=0 proves (3).

### Checks against completed special cases

| Tails R | No terminal connector | Terminal connector allowed |
|---|---:|---:|
| 1 | 6B | 31B |
| 2 | 39B | 72B |
| 3 | (248/3)B | (379/3)B |

For R=2, the unsummed form is
K<14B+25b_1+33b_2. Taking b_2=0 recovers the completed
cycle-11/cycle-12 bound. Taking all b_j=0 recovers the cycle-10
finite pure-burst estimate.

Two independent arithmetic/parser reviewers checked this derivation.
It is a paper lemma, not a new Lean theorem or implemented completeness
claim.

## 3. Remaining proof and implementation work

- Specify the exact family record, original-target cutoff, cap, and
  nonterminal-entry guards for every connector and optional empty list.
- Prove complete greedy parsing under a supplied tail cap R.
- Preserve the entire cycle-12 public selector as fallback.
- Establish new whole classes beyond that wrapper, distinguishing
  raw grammar separation from the S_3 fallback.
- Redo the frozen source audit for multiple separated 00 blocks.
  A bank source at a bridge child may cross several blocks while still
  descending locally. The single-block minimum-tier formula cannot be
  inherited without analysis.
- Only then investigate an input-derived tail cap for a proved named
  subclass. No theorem here bounds the successful tail count for
  arbitrary inputs or asserts universal connector admissibility.

A possible prefix is a sequence of expanding A=P_5 T_1 0 bridges
followed by a final contracting tail. Its full slope and exact cutoff
are easy to calculate, but old-source exclusions and minimum tiers
are new obligations. Avoid presenting a contracting word alone as a
proof of strict public gain.

The separate formal next step remains refinement of closed bit-length
clipping and concrete certificate/program semantics to the existing
internal mathematical interfaces. Universal Collatz coverage remains
the principal missing theorem.

## 4. A concrete unverified repeated-bridge candidate

A later read-only probe suggests the family P_2^t A^r T_q might have
exact frozen tier t+r, for r>=1 and full contraction/cutoff.
The possible proof uses the fact that every prefix ending in 00
ends at an A block and still expands. A source at the first P_5 child
may cross several blocks while descending locally; its composite
endpoint must still be compared with the ORIGINAL target. Reverse
prefix cases contain the final marker A10.

Twenty finite read-only probes agreed with this candidate. One is
P_2^2 A^2 T_4, with residue 1,081,669,883 modulo 2^32,
cutoff 14, observed tier four, and a cycle-12 public gap.
These probes have no new component or replay receipt in cycle 12.
The proposed uniform tier proof requires an independent source audit
before being promoted to a completed theorem. It is a concrete next
test case, not an additional result in the cycle-12 verification totals.
