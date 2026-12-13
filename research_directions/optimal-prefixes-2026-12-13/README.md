# How long can a single source stay optimal?

This continues [inverse competition](../inverse-competition-2026-12-13/README.md).
Use the shortcut $T(x)=x/2$ on even inputs and $(3x+1)/2$ on odd
ones. Start at $X=9n-1$ with $n>0$. Let $h_t$ count odd inputs
before time $t$, and $b_t=2h_t-t$. A comparison to the prefix
through $t$ must have the same endpoint and final balance.
There is no first-hit requirement. A competitor may have passed
a higher balance before the meeting.

Call a prefix **optimal** if the pair (time, starting index)
is lexicographically least among such paths from the section.
Thus a faster competitor wins **even from a higher start**.
At matched balance, saving one odd step saves two shortcut steps.
At equal time the smaller index wins. Include time zero.

## The finite horizon theorem

Let $\ell(n)=1+\lfloor\log_2 n\rfloor$. Here is one sufficient
condition for Collatz verified in Lean.

> For every $n>0$, at time $t=2^{22}\ell(n)$, either the orbit
> from $9n-1$ has already reached 1 (including at $t$), or the
> prefix is not optimal.

We prove the **implication**, not its premise. There is still a
universal quantifier over all positive indices. A time limit on
each individual test is neither a bound on convergence time nor
a bound on jump periods. In particular, a faster competitor from
a higher source need not establish convergence of the tested input
by ordinary induction. The proof uses a different start chosen at
the end of a hypothetical failing path.

### Proof

For each finite comparison a best pair exists. For $u\le t$ and
endpoint $z$ any source is at most $2^t z$, since a shortcut step
loses at most a factor of two. One may instead enumerate inverse
steps $z\mapsto 2z$ and $z\mapsto(2z-1)/3$ when integral.
Every prefix of an optimal path is optimal. A better prefix would
remain better after appending the common suffix.

Assume that all positive inputs below an integer $N\ge2$ converge.
Suppose Collatz fails. By the [record equivalence](../shifted-runs-2026-12-12/RECORD.md)
there is a failing section source $X=9n-1$. All its iterates are
at least $N$. Take the first record of arbitrary height $k$, reached
at time $t$. Among **all** section paths with this endpoint and
balance take an optimal one, say from $Y=9m-1$ at time $u\le t$.
It too fails, and $u\ge k$. Write $a$ for its odd count, so the
original path has $a+r$ such inputs and $t=u+2r$.

An odd multiplier lies between $3/2$ and $(3+1/N)/2$ along
the original path. The new path needs only the lower bound.
Comparison at the endpoint gives

$$
 Y\ \le\ X\left(1+\frac1{3N}\right)^a
              \left(\frac{3+1/N}{4}\right)^r
 \ \le\ X\left(1+\frac1{3N}\right)^a.
$$

No simplicity or bound on repeated visits enters this estimate.
Since $(1+1/(3N))^N<3/2$, blocking in groups of $N$ gives
$\ell(m)\le \lfloor u/N\rfloor+1+\ell(X)$. Thus for every
sufficiently large record $k$ we have
$(N-1)\ell(m)\le u$. By the prefix property this $m$ defeats
the proposed universal test with coefficient $N-1$. Take
$N=2^{22}+1$ using the already checked Lean interval.
This proves the theorem, including the case of arbitrary cycles.

### Scope and comparison

* [Optimum.lean](../../lean/Collatz/Optimum.lean) defines `Best`,
  proves `finite_iff`, `winner`, `Best.prefix` and failure transfer.
* [Gain.lean](../../lean/Collatz/Gain.lean) proves `gain` and
  [Inflation.lean](../../lean/Collatz/Inflation.lean) proves the
  rational block inequality. [Horizon.lean](../../lean/Collatz/Horizon.lean)
  gives `Matches.bits`, `distant`, `criterion` and `criterion22`,
  all in `Collatz.Optimum`. The general criterion accepts any
  independently established verified interval.
* [The cycle refinement](CYCLE.md) proves larger constants in
  ordinary mathematics under Bařina's published verification.
  It also allows a second kind of victory by an arbitrarily
  long rival from a smaller source. It separates a fixed
  indefinitely optimal start from arbitrarily long optimal
  paths whose starting integers may change.
* [Earlier work](RELATED.md) already yields all-prefix
  comparisons for charge-minimizing heads of nonrepeating
  trajectories. The finite horizon here compares actual
  lengths and sources and includes repeated states.
  [Counting first entries](ENTRIES.md) uses fixed charge at
  distinct entry dates. [A refinement](DIMENSION.md) relates
  this to the set of tail corrections.

**Assessment.** This gives a precise target beyond the starting
bit length. It is especially important to test how far genuine
finite examples extend before treating that scale as a source
of rigidity. No efficient search through all such prefixes has
been established.

## What survives past the input bits?

[Two constructions](BEYOND.md) answer this for finite examples.
Infinitely many power-of-two indices minimize **both** source and
time past $4/3$ of their bit length by a logarithmic margin.
Indices with just two ones can exhibit any prescribed parity
factor after the bit length while retaining both minima.
[Prefix counts](UNIFORM.md) show that imposing both minima does
not change the earlier exponential rate. With the physical floor
the rate has an additional $k^{-3/2}$ factor, using the specified
external manuscript for the matching lower bound.

The next constraint to study is the structure of **two** paths
that can merge. See [the signed orbit and mismatch tests](EDIT.md).
The [Lean inventory](../../lean/README.md#optimal-prefixes)
identifies the precise formal scope.
