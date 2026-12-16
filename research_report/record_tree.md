# One ternary tree for inverse records and smaller visitors

[Chapter 90](../lean/book/Chapter90.html) · [Guide](../guide/binary_transducers.md) ·
[Core checks](../lean/stream_records_verification.txt) ·
[Mathlib checks](../lean-mathlib/stream_records_verification.txt) ·
[Finite cross-check](../research_directions/binary-transducers-2026-12-16/decision/edges.txt)

## A node represents an infinite family

Fix the shortcut $T$. An ordinary winner at a target $y$ is
a visit $T^d(x)=y$ whose multiplier $3^{h_d(x)}/2^d$ is
maximal among all visits by date $d$, and whose source is least
among ties. Write $h=h_d(x)$ for its rise count. Include
time zero. This is `Credit.Visit y h d x`.

**Theorem (Lean).** Index a ternary tree by the low digits of
$y$, with the root at depth zero. The node $(h,e)$ addresses
$y\equiv e\bmod 3^h$ where $0\le e<3^h$. It is either empty or
has a unique label $(d,b)$, with $d\le2h$, $0\le b<2^d$.
Every ordinary winning visit with $h$ rises on this address is
given by
$$
           y=e+3^h u,\qquad x=b+2^d u,\qquad u\ge0.
$$
See `Visit.equal`, `Visit.reduce`, `Visit.extend` and
`lookup_iff`. The time bound follows from $2^d\le3^h$.
The [one-word result](multiplier_order.md) supplies uniqueness.
The executable lookup uses `Credit.inspect` on the reduced
target. An inverse query asking about **all** possible sources
must retain the nonwinning paths too.

**Theorem (Lean).** Along the digits of any one target the
winning dates, rises and multipliers are strictly increasing.
At equal dates at most one visit wins. An earlier arrival with
an equal or larger rise count would beat the later one.
At different times the multipliers cannot agree by parity
after cancellation. Starting from an ordinary winner, the test
with $R$ extra rises loses exactly when the next $R$ nodes
contain a mark. Any winning rival can be replaced by an
ordinary winner without increasing its time or rise count.
This proves `Visit.loses` and justifies `query_correct`.

## A list of allowed extra times

**Theorem (Lean).** Suppose the first extra rise that changes
the answer is $j>0$. The extra time $i>0$ of the next ordinary
winner is the **first** time allowance that changes the answer.
The two threshold events are equivalent for the paired values
$(i,j)$. The only possible pairs satisfy
$$
                 2\cdot3^{j-1}\le2^i<3^j.
$$
Indeed the right inequality is the strict win. Remove the
beginning of the rival through its first rise. With at most
$i-1$ extra steps and $j-1$ extra rises the shorter path cannot
win. That proves the left inequality. Now both $(i,j)$ and
$(i-1,j-1)$ satisfy the [clock test](credit_programs.md).
The reverse implication takes the first extra rise making a
difference and uses uniqueness of the first successful date.
See `must_fit`, `Calendar.same`, `NewTrit.step` and
`NewStep.trit`.

The equivalence is for the multiplier test. It transfers to
actual smaller positive visitors where the period thresholds
hold for both queries. A small representative can be tested
directly. The first defeat need not be the first arrival of
a particular visitor.

There is exactly one eligible pair for each number
$k=i-j\ge0$ of extra falls. In closed form
$j=1+\lfloor k/\log_2(3/2)\rfloor$, $i=j+k$.
Indeed $(3/2)^{j-1}\le2^k<(3/2)^j$. Lean proves the exact
integer recurrence. Start at $(1,1)$ and append $(2,1)$ to
the two coordinates by addition if $3^{j+1}>2^{i+2}$, or
$(3,2)$ otherwise. The first eight slots are
$$
 (1,1),(3,2),(6,4),(9,6),(11,7),(14,9),(17,11),(19,12).
$$
See `slot_ok` and `Calendar.is_slot`. An eligible pair need
not occur on a specified path.

## First appearances and visits

**Theorem (Lean).** Every nonempty winning path at time $s$
has a unique parent, the last occupied node strictly above it.
The root always carries the empty path. If the parent's visit
is $(d,x)$ and its child is $(s,v)$ with $j$ additional rises,
the child supplies a [progression certificate](credit_programs.md)
for $x$ with $i=s-d$ extra steps and $j$ extra rises
(`Edge.instruction`, taking the proved `PowerGap.Separation`
as a parameter in core Lean).

The parent realizes the best multiplier strictly before $s$.
Indeed some ordinary winner realizes that best value, and
no intermediate winning visit is possible. Thus with
$y=T^s(v)$ and the notation of [Chapter 21](first_winners.md),
$$
         B_s(y)=3^{h_d(x)}2^i,\qquad
         B_s(y)/3^{h_s(v)}=2^i/3^j.
$$
This is `Edge.attains` and `Edge.profile`. The same label
therefore controls both an earlier appearance of $y$ in a
finite table and the extra time required to beat the parent.
It does not by itself determine the peak time of the orbit.

## One pass counts all first removals

Let $A_{d,j}$ count the surviving representatives in the
first period $[0,2^d3^j)$ of the multiplier test with $j$
extra rises. Write $L_s=A_{s,0}$. Use the pairs
$(i_k,j_k)$ of the preceding recurrence.

**Theorem (Lean with Mathlib).** For $s>0$,
$$
      L_s=\sum_{k:\ i_k\le s}
      \big(3A_{s-i_k,j_k-1}-A_{s-i_k,j_k}\big).
$$
Indeed a representative first removed at date $d$ by the
$j$-th extra rise corresponds to a unique child at $s=d+i$.
It is in the first period exactly when its child is below
$2^s$. These are the two ways to express $y<3^{h_d(x)+j}$
for the corresponding paths. Conversely every such nonempty
child supplies a removal via its unique parent. When the
period triples there are $3A_{d,j-1}$ candidates. The $A_{d,j}$
still surviving give the subtracted term. See `Edge.source`,
`Notice.occurs`, `from_winner`, `origin` and
[`Extra.edge_count`](../lean-mathlib/CollatzAnalysis/StreamEdges.lean).

**Example.** At $s=5$ only gaps $(1,1),(3,2)$ qualify.
The four ordinary winners break up as $3+1$.

| Winner | Height | Earlier date | Earlier source |
|---:|---:|---:|---:|
| 7 | 20 | 4 | 11 |
| 15 | 40 | 4 | 23 |
| 31 | 242 | 4 | 47 |
| 27 | 71 | 2 | 31 |

**Implementation [NoLean].** [The script](../research_directions/binary-transducers-2026-12-16/decision/edges.py)
reuses the Chapter 19 word generator. For each newly occupied
node it looks up the deepest previously occupied prefix.
An edge adds one to the count of removals at its parent's
date and its own rise gap. Each later trit triples the number
of copies removed. The script checks the identity through
$s=18$ and agrees with direct inverse search for **actual**
smaller visitors on all 66 pairs $d+c\le10$ on the first
high period. The method answers many questions from one pass.
It still enumerates ordinary winners.

## What is the right program model? [NoLean]

Here is a direct consequence of [Chapter 79](backward_states.md).
Use $q$ control states and $b$ nonnegative counters starting at
zero. The machine consumes one input symbol per step and adds or
subtracts at most $C$ per counter. Zero tests and
nondeterminism are allowed. No other moves are allowed.
For $n$ padded digits the number of configurations at any
cut is at most $q(Cn+1)^b$. Thus for exact or cumulative
arrival at 1 by the specified deadline $n$,
$$
                  q(Cn+1)^b\ge 2^{\lfloor n/36\rfloor}.
$$
The same bound holds for testing $T^n(x)=T^n(y)$ on two
padded tracks by fixing $y=1$ for even $n$ and $y=2$ for
odd $n$. For independent dates both bounded by $n-1$, fix
$y=1$ and take $n\ge2$. Then meeting is exactly arrival
at 1 by time $n$. The second trajectory offers 1 and 2,
and the last step of a first arrival at 1 is from 2.
The numerical lower bound comes from the Lean construction
of a large identity submatrix. These model reductions are
written arguments. For meetings we used a free second input. The proof need not
apply after existentially quantifying over smaller visitors.

A fixed number of bounded-increment counters with polynomially
many control states therefore does not give compact real-time
recognizers for these exact languages. [One counter](grammar_escape.md)
can still be powerful for a suitable **overapproximation**.
Allowing register updates such as multiplication by three
changes the cost. Each register can then contain exponentially
many values with only a linear number of bits. Use the
[shared circuits](sequential_circuits.md) to measure those
updates. The progression formula and the tree show a different
benefit of the new syntax. We have proved what a program
means on infinitely many inputs, including a completeness
theorem for the bounded question.

**Open question.** Are all eligible slots realized, even at
the root? Can we count whole subtrees of first removals without
generating the ordinary winners individually? See the
[closing assessment](binary_review.md).
