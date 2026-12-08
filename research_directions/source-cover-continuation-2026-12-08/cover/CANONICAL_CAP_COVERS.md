# Canonical cap covers, local obstructions, and the remaining source condition

Date: 8 December 2026. Baseline: main at
`2276b243f2dfa5555e2abce3d4abfb1e8b108393`.

## Result and scope

The frozen [interrupted-envelope theorem](../../switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md)
excludes every completion in a qualifying capped family. It does not prove
that the prescribed actual word has a qualifying cover. This note gives
an exact normal form for that missing cover condition, including arbitrary
gaps and both parities of interval starts.

Three distinctions matter:

1. A single locally invalid pair can defeat **every full-prefix even-block
   partition**. Failure of that corollary need not mean many restarts.
2. With gaps allowed and no restriction on the number of blocks, the exact
   maximum number of capped positions is a path-matching number determined
   by length-two eligibility.
3. Charging the established restart and gap costs gives an exact linear
   dynamic program for the best published sufficient inequality. This is
   a diagnostic reformulation, not a source-dependent bound and not new
   endpoint optimization.

The existing formal slack-one central-band family has a particularly sharp
obstruction. Within the declared cut it has fewer than `5m/8+2` coverable
positions, even with unlimited restarts. At any location, every one of its
valid cap blocks has length at most ten. Thus it cannot meet the published
sufficient cover inequality. This explains a precise limitation of that
family of criteria; it does not construct an actual prescribed-source
survivor.

## 1. Retained contract

Retain all definitions, feasibility conditions, source/target distinctions,
and guards of the interrupted-envelope theorem. In particular,

\[
r=4+2^{54}j,\quad L=2\cdot3^r+1,\quad N=2^L-1,
\quad z=(3^{L+2}+13)/128,
\]

the actual prefix has `p=16`, `S_p=t=51`,

\[
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad\kappa=\log_2 3,\quad n=\lfloor17L/8\rfloor,
\quad s=U_n,\quad m=n-p,
\]

and the predeclared cut is `q=p+d`, `d=floor(3m/4)`.
A formal feasible prefix has positive valuation increments and
`S_i<=U_i`. Actualness still requires the complete source condition,
including terminal oddness. The original descent target remains `N`;
the guard equivalence is used only for `r>=4`, `n<=3L-2`.

Write `B_h=U_{p+h}` and `T_h=S_{p+h}` for `0<=h<=d`.
A valid cap block is an interval `(a,b]` of these relative positions with
`0<=a<b<=d`, `b-a` positive and even, and

\[
T_{a+h}\le B_a-1+\lceil3h/2\rceil
\qquad(1\le h\le b-a).                                      \tag{1}
\]

The integer part of the barrier gives

\[
B_{i+1}-B_i\in\{1,2\},\qquad
B_{i+2}-B_i\in\{3,4\}.                                     \tag{2}
\]

A schedule consists of disjoint valid blocks, with adjacent blocks
allowed. Let `K` be its number of capped positions, `J` its number of
blocks, and `G` the number of nonempty complementary intervals in all
`m-1` free nonterminal positions. Because `m>=64` and `d=floor(3m/4)`,
the unexposed tail after `d` is nonempty. The frozen theorem supplies the
sufficient condition

\[
108477K-1530000J-60000G
\ge 72682(m-1)+2950000.                                    \tag{3}
\]

Any cover found after inspecting a feasible actual prefix may be inserted
in that theorem: its assertion is pointwise for every valid schedule.
The cut is unchanged, and no probabilistic conditioning is being used.
What remains missing is a uniform proof that the actual source supplies
such a schedule.

## 2. Exact maximum possible coverage

Call the edge joining positions `i` and `i+1` eligible when

\[
T_i\le B_{i-1}+1,\qquad T_{i+1}\le B_{i-1}+2.                \tag{4}
\]

These are exactly the two cap conditions for the block `(i-1,i+1]`.
In slack notation `delta_i=B_i-T_i`, they say

\[
\delta_i\ge B_i-B_{i-1}-1,\qquad
\delta_{i+1}\ge B_{i+1}-B_{i-1}-2.                           \tag{5}
\]

The first required slack is zero or one; the second is one or two.

### Theorem 1. Coverage capacity is a path-matching number

Form a path with vertices `1,...,d` and retain just its eligible edges.
If `nu` is the maximum number of pairwise vertex-disjoint retained edges,
then the greatest number of positions covered by any valid cap schedule is

\[
K_{\max}=2\nu.                                             \tag{6}
\]

The schedules in this assertion allow arbitrary gaps, either parity of
start, and arbitrarily many blocks.

**Proof.** A valid block `(a,a+2v]` decomposes into its consecutive
length-two pieces. For the piece starting at `a+2u`, (2) gives
`B_{a+2u}>=B_a+3u`. Its local cap at relative position `h=1,2` is
therefore at least the original block's cap there:

\[
B_{a+2u}-1+\lceil3h/2\rceil
\ge B_a-1+\lceil3(2u+h)/2\rceil.
\]

Each piece is eligible. Decomposing every block produces a matching with
exactly `K/2` edges. Conversely, any matching consists of disjoint valid
length-two blocks and is itself an allowed schedule. Both inequalities in
(6) follow. QED.

The matching number is computed in linear time: take the leftmost
available eligible edge and remove its two vertices, repeating to the
right. To prove optimality, exchange the first edge in an optimal matching
for that leftmost edge if necessary; this cannot collide with any later
edge. Continue inductively on the remaining suffix.

Consequently, a necessary condition for (3) is that its required number
of positions not exceed `2nu`. This necessary condition ignores restart
costs and is not sufficient.

### Corollary 1.1. A bridge to the shallow-occupation counts

Let `H_bad` be the number of ineligible edges, and retain the nested
occupation counts

\[
E_v=\#\{1\le i\le d:\delta_i\le v\}\qquad(v=0,1).
\]

If `O` is the number of odd-length connected components of the eligible
path, then

\[
K_{\max}=d-O,\qquad
H_{\rm bad}\le E_0+E_1,\qquad
K_{\max}\ge\max\{0,d-E_0-E_1-1\}.                          \tag{6a}
\]

**Proof.** A connected component with `v` vertices is a path and has a
matching of size `floor(v/2)`. Summing over components gives `d-O`
covered vertices. Removing `H_bad` edges produces `H_bad+1` components,
so `O<=H_bad+1`.

Put `b_i=B_i-B_{i-1}`. By (5), an ineligible edge `i,i+1` has either
`delta_i<b_i-1` or `delta_{i+1}<b_i+b_{i+1}-2`. The first alternative
requires `b_i=2` and `delta_i=0`. The second requires slack zero when
the two-increment sum is three, or slack at most one when it is four.
Hence the bad edges lie in the union of edges charged to a slack-zero
first vertex and edges charged to a slack-at-most-one second vertex.
Each vertex has at most one outgoing and one incoming edge, respectively,
so this union has size at most `E_0+E_1`. Combining the inequalities and
nonnegativity proves (6a). QED.

This links the cover obstruction to the same shallow counts used in the
occupation criterion. It controls how many positions can be covered with
unlimited blocks. It does **not** bound the restart count or the score
in (3); many individually eligible pairs can still require costly short
blocks. In particular, slack-two or slack-three visits are harmless to
pair eligibility while remaining relevant to aggregate loss and block
duration.

## 3. Full-prefix covers and why one bad pair is enough

Suppose an even prefix of length `2M` is to be covered completely by
adjacent even blocks. Every block boundary then has the same parity as
the original prefix. Define

\[
A_b=B_{2b}-3b-1\quad(0\le b\le M),
\qquad
W_k=\max\{T_{2k-1}-(3k-1),\ T_{2k}-3k\}.                    \tag{7}
\]

By (2), `A_b` is nondecreasing and `A_{b+1}-A_b` is zero or one.
A block of pairs `(b,c]` is valid exactly when

\[
\max_{b<k\le c}W_k\le A_b.                                 \tag{8}
\]

### Proposition 2. Exact full-cover criterion and optimal greedy partition

A full-prefix even-block partition exists if and only if

\[
W_k\le A_{k-1}\qquad(1\le k\le M).                          \tag{9}
\]

When it exists, repeatedly taking the longest valid block from the
current boundary minimizes the number of blocks among all full-prefix
partitions. If `F(b)` is the largest valid end from start `b`, the greedy
ends are `g_0=0`, `g_{j+1}=F(g_j)`. A partition into at most `J` blocks
exists exactly when `g_J=M`, with `F(M)=M`.

**Proof.** If pair `k` belongs to a block starting at `b<=k-1`, (8)
implies `W_k<=A_b<=A_{k-1}`. Conversely, (9) allows the partition into
single pairs. For optimality, observe that `F` is nondecreasing. If
`b'<=F(b)`, the suffix after `b'` of the valid block from `b` is valid
from `b'` because `A_{b'}>=A_b`. If `b'>F(b)`, then
`F(b')>=b'>F(b)` directly. An induction shows that the end of any valid
`j`-block prefix is at most `g_j`. Thus greedy reaches each possible end
with the fewest blocks. QED.

An immediate bad pair `W_k>A_{k-1}` is an obstruction to every full
partition, regardless of how many restart positions are offered. In the
other case, each nonterminal greedy boundary has a precise witness:

\[
W_{g_j+1}>A_{g_{j-1}}.                                     \tag{10}
\]

The greedy boundary list together with (8) and (10) is a certificate of
failure of a specified full-cover block budget. It does not identify
which alternative with gaps is best.

### A single-obstruction formal control

This brittleness is compatible with positive valuations and all barriers.
Assume the retained initial slack is at least two and take an even prefix
of length at least fourteen. In any twelve barrier increments there is
an aligned pair `2,2`: otherwise the six aligned pair sums would all be
three, whereas `3^12>2^19` forces their total to be at least nineteen.
After `2,2`, the next two increments are `1,2`. Indeed
`3^3<2^5` prohibits `2,2,2`, and `3^2>2^3` prohibits `1,1`.

Set every new nonterminal slack to two except for the endpoint of this
`2,2` pair and the following position, where set it to one. All valuation
increments remain positive: they change only by an extra one on entering
the lower slack, and by subtracting one at the later barrier increment
two. The prefix joins the fixed `S_p`, and it can be completed to `S_n=U_n`
with positive final increment. Exactly this aligned pair is ineligible;
the next pair starts with barrier increment one and is eligible.

Thus a single local obstruction destroys every full-prefix partition.
This control asserts neither the central-band endpoint nor actual source
compatibility. It shows why “no partition with at most `m/200` blocks”
cannot by itself be read as “many cap violations.”

## 4. Exact optimization with arbitrary interruptions

The full-prefix greedy rule is insufficient when gaps are allowed: skipping
an early short block can avoid a restart charge and permit a much longer
later block. The following recurrence finds the best score in (3) without
enumerating schedules.

For `0<=a<=d`, let `F(a)` now denote the largest end `b<=d` of the same
parity as `a` for which `(a,b]` is valid; include the empty interval so
that `F(a)>=a`. For a fixed parity, `F(a)` is nondecreasing in `a`.
In fact, rebasing from `a` to `a+2` increases the local cap because
`B_{a+2}>=B_a+3`, so the corresponding suffix remains valid.

Use general nonnegative integer costs `w,c,g`; the published values are

\[
(w,c,g)=(108477,1530000,60000).
\]

Let `C_i` be the maximum score `wK-cJ-gG` on positions `1,...,i`
among schedules whose last position is covered, and let `D_i` be the
maximum score when the last position is uncovered. In `D_i`, the current
uncovered interval's charge has already been paid. Set
`C_0=0`, `D_0=-infinity`; impossible states have value `-infinity`.

### Theorem 3. Exact cover-score recurrence

For `1<=i<=d`,

\[
\begin{aligned}
D_i&=\max\{D_{i-1},\ C_{i-1}-g\},\\
C_i&=wi-c+
\max_{\substack{0\le a\le i-2,\ a\equiv i\pmod2\\F(a)\ge i}}
\bigl(\max\{C_a,D_a\}-wa\bigr).
\end{aligned}                                               \tag{11}
\]

The exact best score for schedules restricted to the declared cut,
including the compulsory unexposed final gap, is

\[
\mathcal M(T)=\max\{D_d,C_d-g\}.                            \tag{12}
\]

In particular, if an actual feasible prefix has

\[
\mathcal M(T)\ge72682(m-1)+2950000,                          \tag{13}
\]

the frozen theorem excludes every critical-total central-band completion.
Conversely, if (13) fails, **no schedule ending by the cut can meet that
published sufficient inequality**. This converse is about the sufficient
criterion, not about possible improvements to its constants or exact
endpoint tests.

**Proof.** If the last position is uncovered, either extend an already
charged gap or begin a gap after a covered position; this is the first
recurrence. If it is covered, the last block has some allowed start `a`.
Its length is `i-a`, its reward is `w(i-a)`, and it incurs exactly one
block charge `c`. The optimal preceding schedule is either `C_a` or
`D_a`; adjacent blocks are allowed. This proves the second recurrence,
with both an upper bound and a realizing construction. Finally, the
nonempty tail extends a current gap at no additional charge, or starts a
new gap after a covered cut position. This proves (12). Inserting its
maximizing schedule in the frozen theorem proves (13)'s implication; the
converse is simply optimality. QED.

### Linear arithmetic complexity

The endpoints `F(a)` are computed separately for the two start parities
using two pointers. A previously valid suffix remains valid as its start
advances by two; only newly exposed length-two pieces must be tested.
Each pointer advances at most `d` times.

For a fixed endpoint parity in (11), the eligible starts form a suffix of
the previously introduced starts, since their `F(a)` are nondecreasing.
Maintain a monotone deque of the values
`max(C_a,D_a)-wa`, adding start `a=i-2` when computing `C_i` and dropping
starts with `F(a)<i`. Each start enters and leaves its deque at most once.
This evaluates (11)--(12) in `O(d)` arithmetic operations and `O(d)`
storage; predecessor choices recover an optimizing schedule if required.

These are operation counts for a supplied prefix. They make no claim
that the astronomical actual prefix can be generated cheaply. Evaluating
this functional by replaying the actual trajectory is not a uniform
source-dependent theorem. The useful next target is an analytic lower
bound for `mathcal M` or a different sufficient source restriction.

## 5. Exact obstruction for the frozen slack-one family

Take `T_i=B_i-1` at every new exposed position. The frozen
[scattered-slot limitation](../../switch-defect-continuation-2026-12-08/review/SCATTERED_SWITCH_LIMITATION.md)
places the corresponding full formal profile in the real central band
for `m>=349`. Its endpoint need not be integral or satisfy the prescribed
source congruence. We do not repeat that endpoint construction here.

### Proposition 4. Coverage capacity and block length at slack one

If `d>=12`, then

\[
K_{\max}=4d-2(B_d-B_0).                                    \tag{14}
\]

At the declared cut, therefore,

\[
K_{\max}<\frac56d+2\le\frac58m+2.                          \tag{15}
\]

Every valid even cap block, whether before or after the cut, has length
at most ten. Consequently no schedule in this profile can satisfy the
published inequality (3).

**Proof.** Put `b_i=B_i-B_{i-1}`. For the slack-one profile, the first
condition in (4) is automatic; the second is exactly
`b_i+b_{i+1}=3`. Thus eligible edges are the pairs `1,2` and `2,1`.
There are no adjacent ones by (2). Also, a length-twelve increment window
has at least seven twos, since `3^12>2^19`, so any increment sequence of
length at least twelve has an adjacent `2,2`.

Deleting the `2,2` edges splits the path into alternating components.
Every interior component begins and ends in two. The first component
ends in two and the last begins in two. Therefore every component has
at least as many twos as ones, and every one can be matched to a distinct
adjacent two within that component. Conversely each eligible edge uses
one vertex with increment one. The maximum matching size is exactly the
number of ones, namely `2d-(B_d-B_0)`. Theorem 1 gives (14).

Since `kappa>19/12`,
`B_d-B_0=floor(theta+d kappa)>19d/12-1`; (15) follows. Even after
discarding all restart and gap charges, the right side of (3) exceeds the
upper bound supplied by (15), because

\[
72682(m-1)+2950000
-108477\left(\frac58m+2\right)
=\frac{39071}{8}m+2660364>0.                                \tag{16}
\]

For the independent block-length statement, a valid block of length
`2v` must satisfy its last cap, hence `B_{a+2v}-B_a<=3v`.
If `v>=6`, the strict comparison `3^12>2^19` and `3^2>2^3` imply
`3^(2v)>2^(3v+1)`, so the barrier difference is at least `3v+1`, a
contradiction. Thus `2v<=10`. Every nonempty block then contributes at
most `1084770-1530000=-445230` to `108477K-1530000J`, before any
gap charge. Its total score is negative, whereas (3)'s required score is
positive. QED.

This obstruction is useful for research selection: improving a cover
algorithm cannot make it cover this formal survivor at the published
threshold. An actual-source argument must rule out such near-barrier
behavior, supply another sufficient condition, or change the controlled
families. The matching test and optimized score identify that missing
property exactly, without asserting that the actual source satisfies it.

## Verification

`verify_cap_covers.py` compares the linear endpoint and score algorithms
with exhaustive interval/schedule recurrences on small feasible prefixes,
checks the full-prefix greedy minimum against exhaustive partitions,
checks matching capacity against unrestricted schedules, and verifies
the slack-one identities and the single-obstruction control with exact
integer-power barriers. Its receipt records the actual finite counts and
source hashes. These checks support the algorithms and controls; the
uniform claims have the proofs above. No historical suite or Lean replay
is represented as part of this component.
