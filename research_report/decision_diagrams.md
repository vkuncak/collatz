# Decision diagrams for unresolved starts

[Chapter 84](../lean/book/Chapter84.html) · [Guide](../guide/binary_transducers.md) ·
[Programs and checks](../research_directions/binary-transducers-2026-12-16/README.md) ·
[Axiom check](../lean/stream_obdd_verification.txt)

We use the integer shortcut $T$, with **no overflow**. An input
width limits the starts. There is no width limit on their orbits.
Numbers still awaiting a particular certificate can include
many whose convergence is already known by other means.

## What a complement saves

Fix the input width and order. The reduced ordered binary decision
diagram (ROBDD) has a node per distinct residual function that
**depends on the current variable**, at each layer. The residual
or cofactor is what remains when the earlier variables have been
fixed. Two different residuals need different subgraphs since
some remaining assignment distinguishes them. Equal residuals
have equal children, and a test with equal children is bypassed.
This characterizes the usual reduction of
[Bryant](https://doi.org/10.1109/TC.1986.1676819).
We count internal nodes only.

**Known and unknown have equal cost on the same domain.** Swapping
the two terminals preserves every cofactor equality and every
dependence. With complemented edges, just flip the sign at the root.
The core check `Obdd.complement` covers both logical tests. On
the dyadic band $[2^{k-1},2^k)$ one can fix the high bit to one
and take the complement on the other bits. If additionally excluding
zero, or taking a complement relative to a nontrivial constraint
while retaining an outside answer, remember the extra operation.

For example, consider [arrival by time $n$](backward_languages.md).
The complement on $k$-bit words has just as many nodes. If all
positive starts converge this whole sequence **eventually** becomes
a trivial positive-input test for each fixed $k$. There is no
guarantee of small diagrams before that happens. A different way
to make the question easier is to change what counts as evidence.

## Exact low-first nodes

One way to discharge $2\le x<2^k$ by induction is to find an
iterate below $x$. Let $Z_t$ count those with **no** such drop
through $t$. At $t=k$, the following description is exact for
$2\le k\le447$ by [first-drop agreement](stream_search.md).
It holds for coefficient survival at arbitrary $k\ge1$.

Use $H,s$ with $3^H<2^k\le3^{H+1}$ and $2^{s-1}\le3^H<2^s$.
At depth $d<k$ the distinct **internal** nodes are exactly
$$
 \left(h_d(x),\ T^d(x)\bmod 2^{s-d}\right),
 \quad x<2^d,\quad
 2^i\le3^{h_i(x)}\ (i\le d),\quad 3^{h_d(x)}<2^k ,
$$
with $h_i$ the number of odd inputs in the first $i$ steps.
This follows from the [minimal machine](survival_machines.md).
The key extra fact for a diagram that may skip tests is that
the two children always differ on some common high part at
every undecided prefix. See `Obdd.actual` and `Obdd.layer64`.
The latter gives a kernel-checked lower bound of **5,687,369**
for nodes testing bit 31 at width 64, even allowing identifiers
outside the node budget for any other answer.

## Costs and orders [NoLean]

For general $k$, subtract one rejection sink and $k-H$ copies
of guaranteed success from the size of the fixed-length complete
DFA. Each layer from $H+1$ through $k$ has one such success
state, reached for example by taking rises throughout. Layers
before that have none. Thus at 64 steps we get
$$
 2\,411\,472\,709-1-24=\boxed{2\,411\,472\,684}
$$
internal nodes for $Z_{64}=27\,542\,195\,013\,871\,668$ starts.
The largest layer contains 487,802,019 nodes at bit 37. These
counts use the two enumerations in [Chapter 76](survival_machines.md).
The earlier bounds for that machine give for this OBDD of
coefficient survival, with $\eta=H_2(\log_3 2)$,
$$
 \eta k/2-O(\log(k+1))\le\log_2(\text{nodes})\le
 \eta k/(1+\eta)+O(\log(k+1)).
$$
Allowing complemented edges gains at most a factor two for
any fixed order since one signed node can supply at most two
distinct functions at the same layer. These bounds are for the
low-first order. The 54,181 ANDs at width 64 in the
[unrestricted circuit](survival_machines.md) are a different
resource. Counting the satisfying assignments of a general
circuit may require its own algorithm.

Here is a selection from [the order experiment](../research_directions/binary-transducers-2026-12-16/decision/orders.txt).
"Signed" uses complemented edges in low-first order. "Ends"
alternates the two ends, starting low. "Best" is the exact
minimum among all orders of the original bits with ordinary
edges where computed. The last column **re-encodes** the
inputs by the first $k$ parities of the trajectory, in time order.

| $k$ | $t$ | $Z_t$ | Low | Signed | High | Ends | Best | Parities |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 226 | 68 | 67 | 104 | 130 | 67 | 21 |
| 16 | 16 | 2,114 | 315 | 310 | 849 | 926 | 309 | 38 |
| 16 | 32 | 633 | 514 | 493 | 572 | 676 | 502 | 447 |
| 16 | 64 | 96 | 221 | 219 | 226 | 276 | 211 | 198 |
| 26 | 26 | 1,037,374 | 8,333 | 8,332 | 230,241 | 198,535 | — | 89 |
| 26 | 27 | 880,959 | 11,472 | 11,456 | 237,954 | 220,170 | — | 4,153 |
| 26 | 39 | 439,842 | 111,472 | 106,729 | 176,916 | 185,265 | — | 81,850 |
| 26 | 104 | 14,394 | 18,561 | 18,551 | 19,000 | 22,190 | — | 16,685 |

The [code](../research_directions/binary-transducers-2026-12-16/decision/orders.cpp)
implements subset dynamic programming as in
[Friedman and Supowit](https://doi.org/10.1109/12.53586).
For a subset $S$ already read, group the accepting assignments
by their values on $S$. Deduplicate their nonempty remaining
sets. The cost of reading $i\notin S$ next is the number of
distinct rows changed by flipping $i$. The empty row never
contributes. Add the optimal cost after $S\cup\{i\}$ and minimize.
We rebuild the optimal diagram to check the cost. For $k\le20$
the inputs to this experiment also agree with direct iteration
on every integer. The small differences at width 16 do not bound
what a good order could save at 64.

## Updating only the outstanding heights

Let $K$ be a known set, meaning that every positive entry
reaches 1. For instance take $K_0=[0,L)$ if the interval
below $L$ is proved. Spend $c$ steps expanding it by
$K_{i+1}=K_i\cup T(K_i)$ and use $K=K_c$. Take $P=[L,2L)$,
$U_0=P\setminus K$ and iterate
$$
                         U_{i+1}=T(U_i)\setminus K .
$$
Then all positives in $P$ converge iff all positives in $U_i$
do, **at each $i$**. This allows exactly equal heights to
coalesce regardless of the starts that produced them. It uses
invariance of reaching 1, including at 1 itself. Zero maps
to zero. The known set can safely be removed each time.
See `Obdd.frontier_iff` and `Obdd.band`.

For a low-first graph write $P_b=\{q:2q+b\in P\}$. Its image
is $P_0\cup(3P_1+2)$. For $3P+c$, a child bit $b$ gives
output bit $(3b+c)\bmod2$ and carry $\lfloor(3b+c)/2\rfloor$,
so there are at most three multiplication requests per node.
Lean proves these recursions (`Obdd.one_image`, `Obdd.triple_bit`,
`Obdd.carry`). Union and difference can involve pairs of nodes.
The [prototype](../research_directions/binary-transducers-2026-12-16/decision/images.py)
keeps shared finite sets of integers with implicit high zeros.
For the reported ROBDD size it expands to the minimum width of
the current set, counts each shared node once at its layer and
omits equal-child tests.

## Costs of the height calculation [NoLean]

| $k$ with $L=2^{k-1}$ | $c$ | First empty | Peak pending ROBDD | Heights at $k$ | Nodes at $k$ |
|---:|---:|---:|---:|---:|---:|
| 16 | 0 | 154 | 4,902 | 2,076 | 3,947 |
| 16 | 4 | 154 | 3,954 | 1,279 | 3,043 |
| 20 | 4 | 183 | 34,644 | 13,847 | 24,667 |
| 22 | 0 | 224 | 141,542 | 78,447 | 105,254 |
| 22 | 4 | 214 | 107,197 | 47,628 | 75,128 |
| 22 | 8 | 213 | 93,341 | 36,373 | 63,236 |

At width 22 cumulative allocated graph sizes over the updates
before compaction for $c=0,4,8$ were 9,097,372, 7,247,362 and
10,558,055 respectively. This counts the live graph again
at each step. It excludes the initial credit calculation and
does not include the memoization tables. A smaller pending
diagram need not mean less work. These experiments neither
extend the Lean interval nor establish a running-time exponent.

**Open question.** Is there an exponential lower bound for
coefficient survival that holds under **all** orders of the
ordinary bits? A small graph on the first $k$ parities avoids
the ordinary-bit limitation, but needs an explanation of what
can be done after step $k$.
