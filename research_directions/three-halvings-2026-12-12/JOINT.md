# Two arithmetic filters and a finite verification list

The first result concerns the [two three-halving rows](../adjacent-runs-2026-12-12/THREE.md)
of S37. The second result covers all positive indices divisible by four.
Both are necessary tests for a **numerically least** failure in the
full section $S=20+27\mathbb N_0$. As before $x=27k+20$.

## Combining the binary and ternary tests exactly

The [incoming-path test](THREE_COVER.md) marks $506739$ of $3^{13}$
classes in A and $191118$ of $3^{12}$ classes in B. A marked input
already has a smaller source meeting it by its first landing.
Write $q_A,q_B$ for the corresponding **unmarked** proportions,
$1-506739/3^{13}$ and $1-191118/3^{12}$.

Run the [binary recurrence](DENSITY.md) at total shortcut time
$n\ge14$, injecting the seeds of just one row at a time. Write
$C_{A,n}$ and $C_{B,n}$ for the completed counts. Among all
$x\in S$ with $v_2(x)=3$ the intersection of the two survival tests
has relative natural density exactly

$$
 \frac{q_A(C_{A,n}+1)+q_B(C_{B,n}+1)}{2^{n-4}} .
$$

Indeed each completed binary word fixes a class modulo a power of
two. Within a row its ternary parameter $m$ has the same freedom
modulo powers of three, since $k=4+8m$ or $28+32m$. The Chinese
remainder theorem gives the product separately in each row. The two
unfinished words per row contribute one class unit after imposing
the final exit bit, by summing the geometric tail at fixed $r$.
For arbitrarily late exits take the limit of the finite unions,
whose omitted tail has density tending to zero. This argument needs
no claim of statistical independence between successive returns.

| Steps from $x$ | Relative fraction left | Reduction factor from S37 |
|---:|---:|---:|
| 14 | $0.01190949$ | 1.48 |
| 32 | $0.00225788$ | 7.79 |
| 64 | $0.00028716$ | 61.21 |
| 128 | $1.20721\cdot10^{-5}$ | 1,456.10 |
| 256 | $5.37884\cdot10^{-8}$ | 326,801.67 |

Entries are rounded. At 256 steps the exact value is below
$(9/512)/326800$. This is a comparison of necessary congruence
conditions. It gives no probability of convergence for an individual
input. A fixed number of steps cannot finish this approach. Each
row still has a positive proportion of unmarked lifts with an odd
run longer than that number of steps.

## A finite criterion with a sublinear number of additional starts

Let $K$ be a nonnegative integer, $X=27K+20$. To establish
convergence for every $k\le K$, it suffices to establish it for

* all $k\le K$ with $4\nmid k$, and
* a computable additional list of indices $j$ with $4\nmid j$ and
  $K<j\le24K+19$, of size
  $O((K+1)^\theta/\log^{3/2}(K+2))$, where
  $\theta=H_2(1/\log_2 3)=0.949955527\ldots$.

Here $H_2$ denotes binary entropy. The total count is
$3(K+1)/4+o(K)$, without a corresponding runtime guarantee.

**Construction.** Put $n=\lfloor\log_2(K+1)\rfloor$ and
$M=\max(2^{20},64n)$. Consider each positive $k\le K$ with
$4\mid k$. Discard it if $F(k)<k$. For $x\ge M$, also discard
it if any actual $v_i=T^i x$ through time $n$ satisfies

$$
 D(v_i\bmod3^7)v_i < x .
$$

Here $D$ is the table of [inverse costs](DENSITY.md), including
the cap 43. For each remaining index take the least retained
representative of its image from the [two-halving theorem](TWO.md).
Add it only if it exceeds $K$. The term “retained” here includes
zero. If a representative is zero the input is already settled.

**Why this suffices.** A failure through $K$ implies a least one.
It cannot be zero. It cannot descend, and every future value of
its section member must satisfy $D(v_i\bmod3^7)v_i\ge x$, by
minimality and the unit merger bound. This argument for $D$ only
uses $x\ge1204$ and membership in $S$. It applies to each initial
valuation. The selected representative shares the failing image,
contradicting its convergence.

**Size.** Inputs below $M$ contribute at most $O(1+\log(K+1))$.
For all others which pass the actual test we have $v_i\ge x/43$.
The same multiplicative correction estimate as in the binary
recurrence gives, for every $0\le i\le n$ and $o_i$ odd inputs,

$$
 3^{o_i}/2^i\ge(1-15i/M)/43>2^{-6}.
$$

The [every-prefix ballot bound](../sparse-formalization-2026-12-12/BALLOT.md#counting-every-prefix)
therefore leaves at most $O(2^{\theta n}/n^{3/2})$ parity words
for $n\ge1$. Each word fixes the section input modulo $2^n$, hence
the index as well since 27 is odd. At most two indices through $K$
lie in each class. This proves the claimed size. A longer pointwise
test can only decrease the additional list.

## Exact finite checks

[The checker](check_joint.py) uses the actual-value test, which can
discard more than the binary recurrence. For the first million indices
it examines **every** positive multiple of four, checking $x<1204$
directly. It does not need a preliminary descent test. After 64
shortcut steps 138 inputs remain. After 128 steps six remain. By
step 155 none remain. Thus in this range the condition on the
750,000 indices in the three nonzero classes modulo four suffices with no additional starts.

Separately we measure the extra starts for the narrower rule omitting
$4\bmod8$. Use the list in [RANK.md](RANK.md), the incoming-path
test, then the actual-value test beginning at the first landing. For
each row enumerate the allowed $w$ directly by CRT at each exact $r$.
Here $N=K+1$. Times are counted from $x$, including its initial run.

| $N$ | Extra indices from the first-landing table | After ternary test and small starts | 32 | 64 | 128 | 256 | 512 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^6$ | 534 | 375 | 78 | 7 | 1 | 0 | 0 |
| $10^8$ | 53,549 | 38,490 | 7,044 | 938 | 41 | 0 | 0 |
| $10^9$ | 535,515 | 385,043 | 70,775 | 9,009 | 391 | 4 | 0 |

The four extra indices left at step 256 are $1537867707$,
$2113443763$, $2187106227$, $2202431874$. The corresponding original
inputs fail the necessary inequality at steps 280, 298, 316 and 284.
These checks establish implications about finite verification lists.
They do not replay convergence of all the retained inputs or raise
the published computational verification limit.

Run `python3 -B check_joint.py` for both calculations. The options
`--counts` and `--lists` select them separately.
