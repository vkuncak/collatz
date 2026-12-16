# Decision diagrams beyond one parity period

[Chapter 87](../lean/book/Chapter87.html) · [Guide](../guide/binary_transducers.md) ·
[Lean receipt](../lean/stream_windows_verification.txt) ·
[Program](../research_directions/binary-transducers-2026-12-16/decision/windows.cpp) ·
[Run](../research_directions/binary-transducers-2026-12-16/decision/windows.txt)

## A test with two lengths

At width $k$ a start $0\le x<2^k$ is determined by the first
$k$ chronological parities of the exact shortcut $T$. We want
to check a rule $P(i,h_i)$ at each $1\le i\le t$, where $h_i$
is the number of odd inputs to date and $t\ge k$. For survival
the rule is $2^i<3^{h_i}$.

Use all $t$ parity variables temporarily. Require both that the
rule holds and that the unique [address](count_dates.md) is
below $N\le 2^k$. Hide the last $t-k$ variables, keeping the
answer "yes" if some completion works. For $N=2^k$ each
prefix has exactly one possible completion **before** checking
the rule. For $N<2^k$ it has zero or one. Indeed, all completions
agree on the low $k$ bits of the address, and a permitted address
has its own actual continuation. Thus this gives the exact
question on $k$ parity variables. For $2\le t\le447$ the survival
rule checks exactly that the start is at least two and has yet to
drop below itself. See `Obdd.only_start`, `Obdd.hide_exact` and
`Obdd.hide_waiting`.

## Two events per continuation

With $m=2^t$, let $p$ be a prefix offset on the circle of
$m$ positions. A suffix with key $s$ accepts just when
$(p+s)\bmod m<N$. As $p$ advances, the only possible changes
are at $-s$ and $N-s$ modulo $m$. In particular, for a list
of $S>0$ suffixes there are at most **$2S$ distinct Boolean
rows**, even though there are $2^S$ subsets. One code counts
the marks passed including those at the current position, with
multiplicity, resetting to zero after all $2S$ marks. Passing
all marks changes each decision twice or leaves it constant.
These conventions include $N=0,m$ and repeated keys. See
`Obdd.sector_lt` and `Obdd.sectors_agree` in Lean.

## A square-root bound on the number of rows

Cut after $d$ parities, with $h$ odd inputs. A group consists
of $A_h$ passing prefixes $u$ and $S_h$ passing continuations
$v$ from $(d,h)$. Every pair gives a passing word. We have
$\sum_h A_h S_h=B$, where $B$ counts all passing words of
length $t$ **before** the address restriction. Use the affine
constant $C(w)$ in $2^{|w|}T^{|w|}(x)=3^{h(w)}x+C(w)$.
The address of $uv$ is $p(u)+s(v)$ modulo $m$, where
$$
 p(u)=-3^{-h}C(u),\qquad s(v)=-2^d 3^{-h-h(v)}C(v).
$$
The prefix need not know the number of rises in the suffix.
Crucially, within a group the whole array of suffix keys is shared.

Take one prefix for each **different nonempty** remaining
Boolean function at the cut. Let $W_h$ count representatives
in group $h$ and put $W=\sum_h W_h$. The two ways to bound
$W_h$ give
$$
 W_h\le\min(A_h,2S_h),\qquad
 W^2\le (d+1)\sum_h W_h^2\le 2(d+1)B.
$$
Empty groups need no special allowance. If the last variables
are hidden, equality of original rows implies equality of
projected rows, so the same bounds apply to the first $k$ layers.

In Lean, `Obdd.Rows` specifies a list of representatives with
pairwise distinguishable, nonempty residual languages.
`Obdd.rectangle`, `Obdd.group_square`, `Obdd.layer_square`
and `Obdd.projected_square` prove the bounds, including after
projection. In an ordered reduced diagram each internal node
at the layer requires a different such row. Summing over $d$
gives at most $\ell\sqrt{2\ell B}$ internal nodes on $\ell=t$
or $\ell=k$ inputs. As in [Chapter 84](decision_diagrams.md),
we exclude the two terminals.

## Building only the sectors we need [NoLean]

The following is a deterministic construction. The geometric
argument gives time and space $O^*(1+\sqrt B)$, where $O^*$
suppresses polynomial factors in $t$ including integer arithmetic,
provided $P$ is evaluable in polynomial time.

* Tabulate prefix and suffix counts on the acyclic graph of
  $(d,h)$ by addition. Skip a state with no accepting continuation.
* Recur from $(0,0)$ with offset 0. After a fall keep $p$.
  After a rise translate by $-2^d 3^{-h-1}$ modulo $m$.
  The update, including the final address, is proved in Lean
  (`Obdd.offset_fall`, `Obdd.offset_rise`, `Obdd.offset_last`).
  At a leaf compare the offset with $N$. A rejected path is
  identically false.
* At each state store a dictionary of **circular intervals**
  of $p$, each with a diagram identifier. A leaf returns the
  whole interval on its side of the threshold. A constant may
  use the whole circle. Each child reports how far one can move
  left and right within its interval. Take the smaller distance
  in each direction. Translation preserves these distances, so
  both children remain valid on the resulting interval. Use
  the component containing the query in case the intersection
  is disconnected. Circular predecessor search tests for a hit.
* Intern the two child identifiers and the variable number,
  skipping equal children. For hidden levels both children have
  already been reduced to terminals, so use Boolean OR. This
  avoids a general union operation. Earlier constant answers
  are also possible. In the program for $N=2^k$ with projection,
  when $d\le k$ and $3^h>2^t$, all future tests are automatic.
  For any offset there is a suffix giving a permissible address.
  Indeed suffix keys run over all multiples of $2^d$ once,
  by the suffix parity bijection and multiplication by the odd
  unit $3^{-h}$. The answer is one on the whole circle.

For the cost bound, at a state the true changes in the **whole
unprojected row** come from the events of the viable suffixes.
At internal nodes the partition is exactly the common refinement
of the translated child partitions before shortcuts. In particular
every split used belongs to those events, even if the projected
answer is the same on its two sides. The constant shortcut only
deletes boundaries. Thus the recursion stores at most $2S_h$
intervals for this group, also at most $A_h$ since each miss has
a path from the root. There are at most two recursive calls per
miss and one at the root. Balanced dictionaries suffice for the
claimed bound. The implementation uses an ordered map for intervals
and a hash table to identify identical nodes. A deterministic
implementation can use ordered dictionaries for both.

The same reasoning works for a deterministic layered automaton
with $g_d$ states at layer $d$ and additive edge weights modulo
$m$. Replace $d+1$ by $g_d$. The required property is the
factorization into paths to and from each state. For example
one may include the [inverse comparisons](parity_diagrams.md)
of fixed depth by retaining the ternary residue in the state.
Their integer score has its own range of validity.

## Time to count and to check [NoLean]

At $N=2^k$, $k\le t\le 2k$, take the survival rule.
By the [entropy bound](isolated_starts.md),
$B\le 2^{\eta t}$ with $\eta=H_2(\log_3 2)$. Thus construction
and counting take $O^*(2^{\eta t/2})$. An exact count from the
diagram uses one addition per node with powers of two for skipped
variables. After step 447 one can test the
[correction interval](stream_search.md) separately and insert
the missing addresses by copying one path per point. Its size
$O^*(2^{k/4})$ fits the budget. The result concerns the actual
drop test including any equality at a positive date.

This is an improvement in the exponential upper bound for
**counting** compared with the particular four-list split in
[Chapter 51](stream_search.md). At $t=k$ use the much smaller
[direct diagram](parity_diagrams.md). Listing still takes at
least the number of outputs, and a small diagram for a given
deadline says nothing about how many further steps will be needed.
There is no new interval of verified convergence here.

## Constructed graphs [NoLean]

Each pair of graphs has the same number of satisfying assignments.
The unprojected version must additionally check that the supplied
extra parities describe the genuine continuation. "Sectors" counts
intervals stored in constructing the projected version. It may
substantially exceed the size of the reduced graph.

| $k$ | $t$ | Waiting starts | Nodes on $k$ bits | Nodes on $t$ bits | Sectors |
|---:|---:|---:|---:|---:|---:|
| 20 | 40 | 5,918 | 3,239 | 62,442 | 557,495 |
| 26 | 39 | 439,842 | 81,850 | 351,419 | 495,727 |
| 32 | 32 | 41,347,483 | 134 | 134 | 134 |
| 32 | 33 | 41,347,483 | 134 | 57,919 | 134 |
| 32 | 34 | 37,979,186 | 28,075 | 81,574 | 39,929 |
| 32 | 37 | 30,231,139 | 114,227 | 219,314 | 182,279 |
| 32 | 42 | 23,155,206 | 658,899 | 1,143,581 | 1,139,152 |
| 40 | 41 | 6,402,835,000 | 204 | 737,082 | 204 |
| 40 | 42 | 5,927,969,450 | 346,922 | 1,046,830 | 493,792 |
| 42 | 43 | 20,850,374,914 | 607,591 | 1,424,682 | 607,612 |

All 27 instances shared with [the earlier orders experiment](decision_diagrams.md)
agree on the number of starts and the reduced projected size. The
program checks both full and projected membership against direct
integer iteration, exhaustively through 18 displayed bits and on a
deterministic sample of $2^{18}$ larger assignments in each run.

## Comparison with threshold diagrams

[Hosaka, Takenaga and Yajima](https://doi.org/10.1007/3-540-58325-4_226)
bound the width for ordinary threshold functions using bounds
from both ends. [Abío et al., Sections 3 and 5](https://arxiv.org/abs/1401.5860)
use intervals of equivalent right-hand sides and cache them
during top-down construction. Our argument uses a related idea
for a wrapping interval, with weights depending on the rise count.
It replaces a bound in the total number of unrestricted inputs
by one in the number passing the automaton. No claim of priority
for the general technique is intended.

**Open question.** At widths where one more step can produce a
new failure, must the projected parity diagram already grow
exponentially at $t=k+1$? The upper bound alone cannot answer this.
