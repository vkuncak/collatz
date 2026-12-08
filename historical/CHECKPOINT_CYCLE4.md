# Cycle 4 checkpoint: guarded recursion and a strict hierarchy

6 December 2026

This checkpoint establishes the four requested contracts for a controlled
recursive certificate construction: a fixed original target, preserved
arithmetic guards, permitted local valuation resets, and independently
well-founded recursive dependencies. Explicit infinite families are proved
to succeed. Universal first descent remains unresolved.

## 1. Repeated transfers and their dependency rank

The base S_0 is frozen at the cycle-3 selector. Each S_(r+1) first inherits
an S_r certificate if available; otherwise it computes one actual maximal
odd/even phase, retains the original target N, and repeatedly uses S_r
certificates at the current checkpoint y. Each successful source has
endpoint z<y. The drain continues only if z>=N.

A source is clipped at the first intermediate value below N. Otherwise a
source such as 13 ->20 ->10 ->5 ->8 would miss its successful crossing of
the original target 7.

The dependency ranks are

$$
R(r,n)=\omega(2r+1)+n,\qquad
D(r,N,y)=\omega(2r)+y.
$$

Resolve-to-drain drops the stage coefficient despite arbitrary finite
initial growth; source calls drop the tier; same-tier continuations drop
the current integer. This ranks recursive calls below omega squared,
not interpreter return events or individual Collatz steps. Each tier is
independently total and returns either a certificate or an explicit gap.

Every source guard is preserved under a conservative dyadic point lift.
The separate symbolic compiler gives exact pullbacks through

$$
F(n)=\frac{An+b}{2^k}:
\quad
n\equiv A^{-1}(2^k s-b)\pmod{2^{k+d}},
\quad
n\ge\left\lceil\frac{2^k u-b}{A}\right\rceil,
$$

for the source guard x congruent to s modulo 2^d and x>=u. Guard
intersection and the original-target threshold are checked. A required
input cannot be silently excluded by strengthening a lower bound.

## 2. Every finite tier is strictly incomplete

Let A_r be the certified acceptance set of S_r for n>1. The selectors
themselves are total functions, so acceptance sets are distinct from their
function domains.

For

$$
W_{t,h}=(110)^t1^h0(10)^{2h},
\qquad
t\ge0,\quad h\ge\max(59,t),
$$

every compatible positive input belongs to

$$
A_{t+1}\setminus A_t.
$$

The source grammar exclusions are proved for every base family, including
the one-phase lookup and all 27-seed suffixes. The minimum successful tier
is exactly t+1; the returned certificate is a prefix of the displayed word.

The full endpoint is

$$
z=\alpha(n+5)+1-
\left[2(3/2)^h+\frac32\right](3/4)^{2h},
\qquad
\alpha=\frac12(9/8)^t(27/32)^h<\frac12.
$$

Compatibility gives n>=7, so z<(n+7)/2<=n. Induction on the leading phases
proves availability of all smaller-tier sources. Any remaining tail
checkpoint is 1 modulo 4 and has the established source 10.

For the subfamily t=0 and h>=59, actual S_1 execution needs more than h and
at most 2h source calls. For h=59,60,64,80 the measured counts are
81,83,88,111. Thus tier one admits unbounded necessary transfer work; its
index is not an arbitrary orbit-step cap.

The family has a total input-derived recognizer: recover t from
v2(n+5)=3t+2, collapse the t copies of 110, recover h from the next odd
run, and check the finite tail guard. A successful tier is therefore known
without searching tiers on this family.

The theorem rules out a fixed finite universal tier for this frozen base.
It does not rule out an input-dependent bound or a different method.

## 3. Relative completeness and the remaining coverage theorem

If n has a first-descent witness within T shortcut steps, S_T(n) succeeds.
Induction uses the shorter remaining witness at each current checkpoint.
Clipping ensures a selected finite source cannot skip the original
crossing unnoticed. Consequently

$$
\bigcup_{r\ge0}A_r
=
\{n>1:\exists T\ge1,\ C^T(n)<n\}.
$$

This is pointwise first descent, not automatically the terminating basin.
Universal coverage of this union would imply Collatz termination by strong
induction on the original input. Increasing tiers without an independent
successful-level bound is therefore still a search for the missing
first-descent property, not a completed global proof.

## 4. Concrete new coverage

The unchanged source grammar, extended only by the repeated-transfer
hierarchy, gives:

| Start | Minimum tier | Steps | Endpoint below original start |
|---:|---:|---:|---:|
| 159 | 1 | 21 | 122 |
| 327 | 2 | 21 | 250 |
| 1819 | 3 | 61 | 1067 |
| 116507 | 3 | 104 | 59173 |

No special new seed was inserted in S_0 to handle 1819.

The finite audit from 2 through 100,000 gives:

| Tier | Certified of 99,999 inputs | First gap |
|---:|---:|---:|
| 0 | 93,236 | 159 |
| 1 | 97,326 | 327 |
| 2 | 98,927 | 495 |
| 3 | 99,546 | 703 |

These are finite audit counts, not natural-density or numerical-record
claims. At tier 3, 453 inputs in that range remain gaps.

The reset-index family has a useful exact reduction:

$$
n_j=\frac{2^{6j+2}-13}{9}
\longrightarrow
M_j=\frac{3^{6j}-1}{8\cdot2^{v_2(j)}}.
$$

The prefix has length 6j+5+v2(j), and M_j>n_j for every j>=1.
It therefore exposes a uniform unresolved target rather than proving it
closed. A finite check of twenty reset indices through tier 4 certifies
thirteen and leaves seven gaps; no all-index conclusion is drawn.

## 5. Actual internal Lean progress

Two new modules, compiled and audited, establish:

- An internal finite parity word and total coefficient-history graph.
- The exact affine identity at every guarded actual prefix.
- Construction of the parity word for any supplied finite length.
- Class descent from all semantic parity guards and the strict threshold.
- Well-founded fixed-anchor dependencies ordered by the current natural.
- Closure of a total sound partial selector to original-target descent or
  an explicit reachable selector gap.

The word evaluator derives the affine identity; it is no longer an
unproved premise at that interface. Symbolic residue/valuation guards
implying the semantic parity guards remain the next formalization task.
The specific executable selector and its tier hierarchy are not yet
internalized.

The new receipt records 42 audited declarations, comprising 30 theorems
and 12 definitions, with 20 representation roots checked. There are 197
audited declarations across four cycles: 157 theorems and 40 definitions.
The only reported kernel axioms remain propext, Classical.choice, and
Quot.sound, with the explicit ambient SetTheory V hypothesis and the
documented upstream bootstrap.

## 6. Verification and source map

All 25 new Python test groups and four experiment replays passed. The four
cycles now record 91 Python test groups. Thirty-four integrated runs checked
10,226 ranked events: 9,934 rewrites and 292 renewals. Thirty runs reached
one and four exposed the intended gaps at 703 and 927. Both rewrite
schedules were used; no run hit its event limit.

All 121 earlier research files in the cycle-3 archive were checked unchanged.
Prior reports and plans remain preserved.

| Directory | Contribution |
|---|---|
| collatz_ordinal/repeated_transfer | Total hierarchy, witness/provenance checker, strict target clipping, exact audits |
| collatz_ordinal/recursive_families | Uniform ladders, exact minimum-tier theorem, reset reduction, complete proofs |
| collatz_ordinal/recursive_dependencies | Exact guard pullbacks, symbolic compiler, ordinal dependency checks, completeness proof |
| collatz_ordinal/formal_cycle4 | Kernel-checked parity evaluator and fixed-target descent-or-gap theorem |
| collatz_ordinal/integration_cycle4 | Full rewrite traces under the unchanged integrated ranks |
| verification_cycle4 | Execution receipt, hashes, and preservation evidence |

Replay with:

    python3 verify_cycle4.py

The component reports give the full proofs and exact boundaries.
Cycle 5 is now investigating input-derived adaptive tiers for broader
phase grammars and formal dyadic progression guards.
