# Worst errors for the inverse estimate

[Guide](../guide/fall_charges.md) ·
[Chapter 27](../lean/book/Chapter27.html) ·
[Research log](../research_directions/inverse-error-2026-12-15/README.md)

Use $T(x)=x/2$ for even $x$ and $(3x+1)/2$ otherwise.
At deadline $n$, let $a_n(y)$ be the least nonnegative
start reaching $y$ at some time $s\le n$. Let $p=P_n(y)/2^n$
be the best multiplier $3^h/2^s$ over these visits from
**all** starts. Empty visits are included. Put
$$
 D_n(y)=\lfloor y/p\rfloor,\qquad E_n(y)=D_n(y)-a_n(y),
 \qquad F_n=\max_{y\ge0} E_n(y).
$$
Here $F_n$ is an error statistic, distinct from the
landing map $F$. The [shift theorem](target_shifts.md)
lets us take the maximum over $y<3^n$. The growth of this
finite maximum with $n$ is a different question from the
[relative error as the minimum grows](recovery_rows.md).

## Charging falls

**Theorem (core Lean).** For a visit from $v$ with $s\le n$
steps and $f$ falls,
$$
              D_n(y)\le v+\min(f,b)
$$
whenever $h+b=n$ and $3^h\le P_n(y)$. In particular
$E_n(T^n x)$ is bounded by the fall count of **any**
$n$-step visit to that point.

**Proof.** Use the coordinate $x+1$. A rise multiplies
this by $3/2$. A fall adds one before multiplying by $1/2$.
Every suffix multiplier is at most $p$, since the suffix
itself is another visit. Let $q=3^{s-f}/2^s$. Pay for the
last $\min(f,b)$ falls by $p$ each, including the fall
itself in the suffix. The earlier steps use the bound
$z+1\le q'(v+2^r)$ at the end of a prefix with multiplier
$q'$ and $r$ falls. This follows by induction, or replace
the last $r$ by $r+1$ at a fall and use $2^r\ge1$ at
a rise. We obtain
$$
 y+1\le q(v+2^{\max(f-b,0)})+p\min(f,b).
$$

If $f\le b$ then $q\le p$. Otherwise $s-f\le h$ gives
$q2^{f-b}=(3/2)^{s-f}2^{-b}\le 3^h/2^n\le p$.
Consequently $y/p<v+1+\min(f,b)$, which proves the claim.
For the last assertion choose $v=a_n(y)$ and take $h,b$
from the other path.

[FallCharge](../lean/Collatz/FallCharge.lean) proves the more
general inequality `capped_charge` for any bound on the
relevant suffix multipliers. The proof of `shifted_charge`
needs just $s\le n$ **or** $s-f\le h$. Thus the argument
can be reused for [odd visitors](odd_visitors.md) with
no absolute deadline, when a winning path provides the cap.

## The quarter bound

**Theorem (core Lean).** $4E_n(y)\le n$ for all $n,y$.

Choose a visit from $a_n(y)$ with $a$ rises and $f$ falls.
The ordinary coordinate gives $3E_n(y)\le a$ since each
rise adds at most one third of the best multiplier to the
endpoint. The new estimate gives $E_n(y)\le f$. Add and
use $a+f\le n$. The kernel proof is `excess_quarter`.
The example $E_5(71)=1$ attains the rounded bound.

## Two ways to correct a table

**Theorem (core Lean).** Let the corrected test accept $y$
if $D_n(y)<N$ or if a visit by $n$ starts at $v<N$ with
$N\le v+b$. With $b\ge\lfloor n/4\rfloor$ the accepted
set is exactly the set seen in the $N$ rows by the deadline.
For any $b$, it contains every height visited with at most
$b$ falls and contains no false positives.

For the first statement apply the quarter bound at the
minimum. For the second, use $D_n(y)\le v+f$. Soundness
uses $a_n(y)\le D_n(y)$. See `patch_quarter` and
`visit_patch` in [ClockError](../lean/Collatz/ClockError.lean).

## How the fall clock recovers the maximum

**Theorem (core Lean).** For $N=2^k$, $k>0$, let $S_b(k)$
be the latest time reached by some $k$-bit start with at most
$b$ falls. At every deadline $n\le S_b(k)$ the largest accepted
height with the same $b$ is
$$
          \max_{0\le t\le n} M(k,t).
$$
The same correction gives the first crossing of any threshold
through that horizon.

Take the first record time at which the running maximum is
attained. If $3b<2N$ the [record alignment theorem](fall_clock.md)
gives a visit at this time with at most $b$ falls. Otherwise
$b\ge N/2$ includes the whole band. For the converse every
accepted value occurs in the table. Its largest value agrees
with the band maximum through the deadline by
`FirstRows.maximum_iff`. Apply this at each earlier deadline
for the threshold claim. The Lean names are `patch_record`,
`patch_maximum` and `patch_first`. This accounts for the extra
forward rows. The inverse search has its own cost. The theorem
addresses a running maximum, with no need to recover the value
in a specified single column.

## Exact errors from winning words

**Theorem (core Lean).** Suppose the parity word $w$ has
$n$ steps, $h$ rises and ordered constant $C(w)$ in
$$
           2^n y=3^h x+C(w).
$$
Write $A(w)=C(w)/3^h$ and $L(w)=\lfloor A(w)\rfloor$.
If the path has the best multiplier then
$D_n(y)=x+L(w)$ and $E_n(y)\ge L(w)$.
If $w$ also wins ties by the smaller start, and $x\ge2^n$,
then $a_n(y)=x$ and $E_n(y)=L(w)$. The exact interval of
table sizes giving a false negative is $x<N\le x+L(w)$.

Substitute the multiplier in the definition of $D$. The
[one-copy argument](one_binary.md) gives the minimum. If
$r<2^n$ realizes $w$ with endpoint $z$, use $x=r+2^nj$
and $y=z+3^hj$ for arbitrary $j\ge1$. Hence arbitrarily
large targets have this exact error. The implications
`live_error`, `live_miss`, `live_progression` and `late_error`
in [ErrorWitness](../lean/Collatz/ErrorWitness.lean) use only
the core direction of the one-copy theorem.

## The order maximizing the unrounded cost

**Theorem (core Lean).** A ballot word has multiplier at least
one at every prefix. Over all ballot words of length at most
$n>0$, $A$ is maximized by $w_n$ obtained as follows. For the
first $n-1$ positions take a fall whenever the ballot constraint
permits one, and a rise otherwise. End with a rise. Use the
empty word at $n=0$. Put $B_n=L(w_n)$.

**Proof.** Prepending a rise sends $A$ to $(1+2A)/3$ and
prepending a fall sends it to $2A$. Both operations preserve
order. A word shorter than $n$ can be extended by rises. At a
place where a fall is permitted, with at least two letters left,
move the first subsequent fall left across the preceding rises.
Each $10\mapsto01$ is permitted, increases the cost at that
position by $1/3$, and leaves both counts unchanged. If the
remaining word is all rises, first change the last 11 to 01,
replacing $5/9$ by $2/3$. A legal fall stays legal after rises.
Induction on the remaining length gives the stated rule.
See `move_fall`, `best_order` and `max_cost` in
[LastRise](../lean/Collatz/LastRise.lean).

## When the word bound is sharp

**Theorem (core Lean).** For $y\ge3^n$, $E_n(y)\le B_n$.
If $w_n$ wins then equality holds at arbitrarily large
targets. The upper bound extends to **all** targets under
the following finite-horizon hypothesis (`ReturnByContraction`).
For every start and every $i\le n$ with $3^{h_i}<2^i$,
some $1\le j\le i$ satisfies $T^j x\le x$.

Indeed for any visit from $v$ with word $w$ we have
$D_n(y)\le v+L(w)$ by comparing its multiplier with $p$.
For large targets [one shift](target_shifts.md) makes a
visit from the minimum a winner at its own length, hence
ballot. For general targets take the earliest visit from
the minimum. It stays strictly above its start at positive
times up to the endpoint. Cutting at a violation would
decrease either the start or the time at the same start.
The hypothesis therefore gives the ballot condition. The
lower bound is the preceding progression construction.
See `large_error_bound`, `error_bound_of_return`,
`exact_large` and `exact_all` in [ErrorMaximum](../lean/Collatz/ErrorMaximum.lean).

## An exact maximum at 51 steps

**Theorem (core Lean).** $F_{51}=8$. Equality holds at every
target $870424693770230+3^{33}j$ with $j\ge0$, from minimum
$352581544991739+2^{51}j$.

The proposed word has 33 rises. The kernel checks the first
realization, its tag eight and the bound $P\le3^{33}$ using
[profile pruning](../lean/Collatz/ProfileCheck.lean). The actual
visit supplies the reverse inequality. The quarter bound leaves
four smaller starts to check. This proves the word wins and
establishes the progression including $j=0$ (`eight_rows`).

To check the upper bound at all targets, a counterexample to
`ReturnByContraction` would stay strictly above $x$ through
a contraction at $i\le51$. With $h$ rises, using the floor
$x$ in [the fall inequality](fall_clock.md) gives
$$
      2(x+1)(2^i-3^h)\le(i-h)2^i.
$$
The finite check on $0\le h\le i\le51$ rules out $x\ge400$.
For every smaller start check multipliers until returning to
or below $x$ or exhausting the budget. [RowReturn](../lean/Collatz/RowReturn.lean)
proves the reduction (`finite_return`), discharges the tests
with `decide +kernel` and concludes `maximum51`.

## The connection to first drops

**Theorem (Lean with Mathlib, explicit input).** Assuming
`Comparison.SmallStartCST`, $E_n(y)\le B_n$ for every $y$
and $n<10439860591$. In [ErrorRange](../lean-mathlib/CollatzAnalysis/ErrorRange.lean)
the statement `error_range` uses [the earlier threshold](fall_clock.md)
from `ScoreRanges.all_starts`. Equality for a given $n$ still
needs a winning word. No such input is needed at $n=51$.

[Terras](https://doi.org/10.4064/aa-30-3-241-252)
and [Garner](https://doi.org/10.1090/S0002-9939-1981-0603593-2)
compare the first contracting multiplier with the first
actual drop. We use a weaker non-strict return, with $0,1$
handled directly. The finite input for $2\le x\le28\cdot10^{18}$
is [Rozier and Terracol, Corollary 5.4](https://arxiv.org/pdf/2502.00948v5#page=17).
The time threshold is due to [Gurwell, Corollary 4.2](https://doi.org/10.5281/zenodo.22022716).

The [earlier ordered-offset bound](sections/arithmetic_approximation.tex)
places rises as late as possible with a fixed number of rises
before a first contraction. Gurwell's Theorem 6.4 uses the
associated rotation sum. Here we vary the number of rises,
fix a deadline and normalize by $3^h$. The last rise rule
handles the change of objective. Converting the resulting
quantity to an actual inverse error also requires a comparison
with rivals at the same target.

**Open question** Does $w_n$ win at every deadline? Even a
positive answer would concern a family of inputs, with no
requirement that the same ordinary integer realize the
words at all lengths.
