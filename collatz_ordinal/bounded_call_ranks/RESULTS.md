# Cycle 8: finite intrinsic ranks for the bounded call graph

The actual maximal odd/even setup has a finite quadratic bound in its
original input. Keeping that bound changes the ordinal analysis:

- The unrestricted abstract setup graph has intrinsic height omega squared.
- The graph obtained by restricting only setup to `1<=y<=N^2` has intrinsic
  height **omega**, with an explicit exact natural rank at every node.
- Every actual setup, including one clipped at the original target, obeys
  this quadratic bound.

Thus the omega-squared lower bound belongs to the abstraction that permits
arbitrarily large setup resets from a fixed input. It is not a lower bound
on the concrete hierarchy's logical dependency relation. This identifies
a limitation of the abstraction; it does not establish Collatz coverage.

## 1. The precise carrier and four dependency schemes

Write R_r(n) for a resolver at level r>=0 and input n>0. Write
D_(r+1)(N,y) for a drain at level r+1>=1, anchor N>0, and current y>0.
The carrier imposes **no condition y>=N**. This is the full positive carrier
used by the original formal call relation, not the smaller collection of
continuing drain states typically reached by the executable selector.

The bounded graph has four parent-to-child edges:

| Edge | Side conditions |
|---|---|
| R_(r+1)(n) to R_r(n) | Same positive input |
| R_(r+1)(N) to D_(r+1)(N,y) | `1<=y<=N^2` |
| D_(r+1)(N,y) to R_r(y) | Same positive current |
| D_(r+1)(N,y) to D_(r+1)(N,z) | `1<=z<y`, same anchor |

Only the setup scheme is restricted relative to the full formal graph.
In particular drains below their anchors remain in the carrier, and their
source and continuation edges remain available. A return to an earlier
caller is not one of these four edges.

## 2. Exact natural rank

To distinguish nodes from their ranks, write rho for the natural-valued
function. Its exact formulas are

\[
\rho(R_0(n))=0,
\]

\[
\rho(R_r(n))=n^{2^r}+2r-1\qquad(r\ge1),
\tag{1}
\]

\[
\rho(D_{r+1}(N,y))=y^{2^r}+2r\qquad(r\ge0).
\tag{2}
\]

The anchor does not occur in (2), but it remains part of the typed node and
must be preserved by continuation. A rank comparison alone does not justify
changing an anchor.

### Strict decrease on every edge

**Inheritance.** The level-one case decreases from n^2+1 to zero. At higher
levels, put p=2^r and x=n^p>=1. The drop from R_(r+1)(n) to R_r(n) is

\[
x^2-x+2\ge2.
\]

**Setup.** With p=2^r and y<=N^2, the rank drop is

\[
N^{2p}-y^p+1\ge1.
\tag{3}
\]

This formula also covers r=0, since D_1(N,y) has rank y. Equality in (3)
holds exactly at the maximal allowed setup y=N^2.

**Source.** At drain level one, the drop to the base resolver is y>=1.
At every higher drain level, the source edge drops the rank by exactly one:

\[
\rho(D_{r+1}(N,y))-\rho(R_r(y))=1\qquad(r\ge1).
\]

**Continuation.** For z<y,

\[
y^{2^r}-z^{2^r}\ge y-z\ge1.
\]

At drain level one, a unit countdown decreases the rank by exactly one.
At higher drain levels, any such continuation drops by more than one.

These comparisons need only integer order, powers of positive integers,
and the explicit setup bound. They require no assumption that a resolver
finds a certificate rather than returning a gap.

## 3. Why the rank is intrinsic, not merely an upper bound

There is an attained dependency path of exactly the displayed rank.
Starting from R_r(n), repeatedly choose a setup at the largest permitted
current, followed immediately by its lower-level source call:

\[
R_r(n)\to D_r(n,n^2)\to R_{r-1}(n^2)\to\cdots.
\]

After these level changes, the path reaches a level-one drain with current
`n^(2^r)`. It then counts down through every smaller positive current and
finally calls a rank-zero resolver. Every edge on this path decreases
(1)–(2) by exactly one. Its length is

\[
n^{2^r}+2r-1.
\]

For a drain above level one, first take its source edge and then the same
maximal path. For a level-one drain, count down directly. Their lengths are
exactly (2).

Strict decrease supplies an upper bound on every path, while these attained
paths supply the matching lower bound. Therefore (1)–(2) are the intrinsic
node ranks. For example R_3(2) has exact rank 261, and the finite witness
contains 261 edges, each with a rank drop of one.

Every node rank is finite. The ranks of D_1(N,y) are y, unbounded over
positive y. Consequently the whole bounded graph has height exactly omega.
The same conclusion follows from the unbounded finite heights of R_1(n).

The independent formal-cycle-8 development identifies these formulas with
the internal Chapter-2 intrinsic rank and proves height omega. Its formal
unrestricted graph has resolver rank omega*r and drain rank omega*r+y,
and global height omega squared. The distinction is the setup relation,
not a disagreement between two rank calculations for the same graph.

## 4. A simpler upper rank, and why it is not minimal

The first proposed natural rank also works:

\[
F(R_r(n))=(2n)^{2^r},
\qquad
F(D_{r+1}(N,y))=(2y)^{2^r}+y.
\tag{4}
\]

Inheritance squares a value at least two; a source edge drops by y; and
continuation is strictly increasing in its current. For setup, with
p=2^r and A=(2N^2)^p,

\[
F(R_{r+1}(N))-F(D_{r+1}(N,y))
\ge(2^p-1)A-N^2\ge N^2>0.
\]

This is a valid upper rank, but it can be substantially larger than the
intrinsic rank. Its base resolver leaves have value 2n, whereas the exact
rank of every such leaf is zero. For R_3(2), (4) is 65536 while the intrinsic
rank is 261. Both ranks are exposed in the code, with the exact one as the
default.

The bounded formulas do not rank the unrestricted setup graph. For example
the unrestricted edge R_1(3) to D_1(3,10) is permitted there, but both endpoints
have bounded-model rank 10. The quadratic condition rejects this edge
because 10>3^2. It is essential to the theorem.

## 5. Every actual setup satisfies the quadratic cap

Let n>=3 be odd, and write its actual maximal odd-run decomposition as

\[
n+1=2^h a,\qquad h\ge1,\qquad a\ge1\text{ odd}.
\]

After h odd shortcut steps the value is

\[
X=3^h a-1,
\]

which is even. Every checkpoint after at least one following even step
satisfies

\[
1\le y\le X/2
<\frac{(n+1)^2}{2}\le n^2.
\tag{5}
\]

For the middle strict inequality, `3^h a<4^h a^2=(n+1)^2` follows from
h>=1 and a>=1. For the final comparison, `(n+1)^2<=2n^2` holds at every
integer n>=3. Thus (5) is a uniform statement for every positive odd phase
start, with no Collatz termination assumption.

### Clipped setup points are covered too

The executable hierarchy may stop its initial phase as soon as a value
falls below the original target. This can occur before the end of the full
maximal even run. The internal odd steps strictly increase positive inputs,
so an early target crossing can only occur after an even step. Therefore
the same bound (5) covers the clipped checkpoint.

Examples make the distinction explicit:

| Original n | Post-even checkpoints | Full phase endpoint | First target-clipped checkpoint |
|---:|---|---:|---:|
| 3 | 4, 2, 1 | 1 | 2 |
| 15 | 40, 20, 10, 5 | 5 | 10 |
| 27 | 31 | 31 | 31 |
| 31 | 121 | 121 | 121 |

When the clipped value is already below n, the executable resolver closes
instead of starting a continuing drain. The bounded graph nevertheless
allows that positive below-anchor state, so the arithmetic inclusion remains
valid whether or not a drain is actually invoked.

The other actual dependency schemes have the required shape: inherited
lookups lower the level; source lookups use the current checkpoint at a
lower level; and an accepted continuing source strictly lowers that
checkpoint while retaining the original anchor. Hence actual logical
dependencies are included in the bounded graph, subject to the explicit
implementation refinement described here.

**Formal boundary.** The graph ranks and their intrinsic heights are
kernel-checked in `formal_cycle8`. The concrete Collatz phase inequality,
clipped-checkpoint inclusion, and connection to the Python interpreter are
paper/integer-code arguments in this module; they are not newly claimed as
formalized Collatz implementation theorems.

## 6. Actual logical dependencies and the scope of the result

The inclusion above gives a finite upper rank at every actual call state.
It does not generally give that state's exact actual dependency height:
the bounded graph permits many setups that the deterministic Collatz phase
does not choose. It even permits abstract setup edges from n=1, whereas
the actual stopped resolver immediately returns there.

Globally, the actual logical dependency relation still has arbitrarily long
finite paths. The cycle-4 families with h>=59 force more than h known-source
uses before their original target is crossed. Thus they contain **at least
h continuing-drain edges**. Taking h arbitrarily large gives the matching
lower bound omega, while inclusion in the bounded graph gives the upper
bound omega. This conclusion is about the logical dependency relation with
drain-continuation edges.

It is not a physical call-stack bound: the Python implementation realizes
continuation with a loop. Nor is it a running-time or bit-complexity bound.
Base resolvers still perform arithmetic even though they are dependency
leaves of exact rank zero, and a call tree can have many branches. Returning
to a caller can increase the rank displayed for the current interpreter
frame; returns are not dependency edges.

Most importantly, a total resolver may return a coverage gap. These natural
ranks prove well-foundedness of proof search at a fixed supplied level,
not that every positive input receives a descent certificate. No rank
decreasing along every Collatz step, and no universally sufficient
input-dependent hierarchy level, has been established here.

## 7. Symbolic checking and large values

`rank(call)` returns the exact natural as the expression
`base^(2^exponent_level)+offset`. It does not build the power. The edge checker
validates the complete typed rule and applies the inequalities in Section 2.
For instance at level 1,000,000 it checks the maximal setup from input 27 to
current 729 and proves an exact rank drop of one using `(27^2)^p=27^(2p)`.
No enormous integer or exponent is materialized.

An optional `materialize` method evaluates modest examples under an explicit
output-size budget. Exceeding that budget declines numeric display, while
the symbolic rank and its proof remain available. This budget is unrelated
to selector fuel or the mathematical existence of the natural rank.

Some exact ranks at input 27 illustrate the growth:

| Resolver level | Exact rank or its bit length |
|---:|---|
| 0 | 0 |
| 1 | 730 |
| 2 | 531444 |
| 3 | 282429536486 |
| 8 | 1218 bits |
| 16 | 311617 bits |
| 1000000 | `27^(2^1000000)+1999999`, retained symbolically |

The exact rank at input 1 is only 2r for r>=1, even at huge r. The expression
evaluator handles this case without constructing a power, while the looser
upper rank (4) remains enormous there. Size and minimality should therefore
not be inferred merely from the presence of exponent notation.

## 8. Verification and reproduction

Six test groups cover:

- All four edge schemes on 612 finite instances, checked independently
  against exact integer values for both rank formulas.
- Exact ranks against the separate maximum-child recursion oracle and
  attained maximal paths, including the 261-edge example.
- The full positive carrier, including below-anchor drains, and rejection
  of changed anchors, incorrect levels, returns, and uncapped setups.
- Symbolic checks at level 1,000,000 without materialization, plus a large
  materializable comparison and the special base-one case.
- Actual phase bounds across varying odd/even-run lengths, large Mersenne
  starts, and clipped checkpoints, independently compared with the existing
  `trace_to_target` routine.

The JSON experiment records four very large symbolic edges, nine actual
phase examples, the maximal-path witness summary, rank growth, and the
unbounded-setup negative control. Reproduce from the bundle root:

```bash
python -m unittest collatz_ordinal.bounded_call_ranks.test_ranks -v
python -m collatz_ordinal.bounded_call_ranks.experiments
```

Files are `ranks.py`, `test_ranks.py`, `experiments.py`, `results.json`, and
this report. The shared `Call` type is imported from `call_height/models.py`;
the edge checker and symbolic inequalities are implemented independently.
`call_height/REPORT.md` supplies the broader model comparison and strictly
increasing general-cap result.

The sharpened ordinal conclusion is therefore precise: omega squared is
minimal for the unrestricted-reset abstraction, while the retained
quadratic arithmetic bound already reduces the relevant logical dependency
height to omega. The separate arithmetic coverage problem remains open.
