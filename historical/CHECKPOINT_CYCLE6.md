# Cycle 6 checkpoint: sharp grammar and internal call graph

Date: 6 December 2026. The consolidated research report and revised plan
now cover all six completed cycles. This checkpoint adds three reviewed
components without changing earlier research sources or the frozen base.

## Sharp arithmetic theorem

The variable-phase grammar

\[
W=\left(\prod_i1^{a_i}0\right)1^h0(10)^{2h},\qquad a_i\ge2,
\]

now requires only h>=3, with the unchanged exact budget
3^(A+3h)<2^(A+t+5h). Every compatible positive input has original-target
descent and exact minimum frozen-hierarchy tier t+1.

The finite source bank has 58 words, including 36 odd-starting words.
Every odd-starting bank word ends in 00; none contains 10101010. The new
word avoids the first pattern and contains the second, so neither can
prefix the other. This excludes entire cylinders with no length cutoff.
The terminal h=5 pump case and the final one-source expanding slope are
checked separately. At h=2 the whole terminal class is already in S_0
through 11010, making three sharp for this exact-tier theorem.

The independently total parser retains its initial-input precision
budget 2*bitlength(n+5), and the public selector retains all S_3 and all
cycle-5 adaptive successes.

## Concrete and quantitative gain

The least new grammar input outside A_3 is **23,379,963**, with preliminary
list (2,2,2,2), terminal h=3, and exact tier five. Its hierarchy certificate
reaches 19,995,985 in 24 steps; the full 28-step family word ends at
11,247,742. A parameter enumeration of 63 families and an all-h>=8 lower
bound prove minimality within this grammar.

Exact rational enclosures give total raw-grammar density approximately
1.8039133003732842e-5 and increment beyond A_3 approximately
3.4669615799120780e-8. The exact gain over the cycle-5 public selector is
the finite rational sum of classes with 3<=h<=58 and t>=3. A no-00 finite
prefix bound proves natural-density existence. No density of A_3 itself
is assumed, and no sampled frequency is substituted for these sums.

## Internal ordinal graph

Two new Lean modules construct typed invocations, a total internal rank
graph into omega squared, and an internal dependency graph. Their ranks are

\[
\rho(R(r,n))=\omega(2r+1)+n,
\qquad\rho(D(r,N,y))=\omega(2r)+y.
\]

Inheritance, arbitrary finite setup resets, lower-tier source lookup,
and decreasing-current continuation all strictly lower the rank. The
internal dependency graph is kernel-checked well founded. The graph is
a structural overapproximation; it does not rank interpreter returns,
verify every concrete Python transition, or establish universal coverage.

## Evidence and limits

The combined `python3 verify_cycle6.py` replay passed **14 new test groups**
and both experiment jobs. The arithmetic suite records 16 family replays.
Independent reviewers checked all base exclusions, parser completeness,
minimum-input parameter enumeration, and exact density accounting.

The formal replay passed **40 new public declarations**: 27 theorems and
13 definitions, all 40 representation-audited. Only the standard three
kernel axioms occur; the explicit ambient SetTheory V hypothesis and
documented bootstrap assumptions remain. All 65 hashes recorded by
formal cycles 1–5 are preserved.

Cumulative totals: **118 Python test groups and 259 audited Lean public
declarations** (205 theorems, 54 definitions). Every fixed original tier
remains strictly incomplete; the adaptive grammar's reset-family
complement remains explicit. Universal Collatz termination is unproved.

Read [the consolidated report](Collatz_Ordinal_Research_Report.md),
[the revised plan](Collatz_Ordinal_Revised_Plan.md), and the component
reports in `sharpened_families`, `sharpened_dependencies`, and
`formal_cycle6` for complete statements and verification boundaries.
