# The size of the maximum after the compulsory fall

All times are shortcut times. Let $M(k,t)$ denote the maximum at exactly
time $t$ over $2^{k-1}\le x<2^k$.

**Main consequence.** Fix any $0<\epsilon<1$. On a set of positive
bit lengths of natural density one, uniformly for
$1\le v\le (1-\epsilon)\log_2\log_2 k$,

$$
 M(k,k+v)=(1+o(1))\frac{3^{k+v-1}}{2^v}.
$$

In particular this holds for each fixed positive offset. In this
range, for those lengths, every maximum is attained by a unique
start with exactly one fall. One start suffices for the *lower
bounds* at all the indicated times. Which start actually wins can
depend on the time. The leading term is one third of the
extrapolation of the initial all-rises envelope.

The finite simultaneous inequalities and exception count below
are in [FallLengths.lean](../../lean/Collatz/FallLengths.lean).
The limit argument and the overlapping tests in the second part
are written proofs. They concern **bit lengths**, allowing a
very sparse collection of starting integers within each band.

## 1. A finite theorem with no asymptotic notation

Fix integers $s,g\ge1$. Write $L=g+s$ and $B=2^L$. We call $k$ a hit
if there is an $x$ in the band with

$$
 x+1>2^k-2^{k-g},\qquad e(k+s,x)=1.
$$

Here $e$ counts even inputs, as in [the exact test](README.md).
For $j\ge0$ and $C\ge3+g+Lj$, among the $2 B^j$ consecutive
lengths starting at $C$, at most $2(B-1)^j$ can miss. At every
hit in that interval, for every $1\le v\le s$,

$$
 (1-2^{-g})\,\frac{3^{k+v-1}}{2^v}\le M(k,k+v),
 \qquad
 M(k,k+v)+1\le\frac{3^{v-1}(3^k+1)}{2^v}.
$$

**Proof.** The same start has fallen exactly once by each of the
earlier deadlines since a first fall is compulsory by $k+1$.
Multiply the lower bound on $x$ by the product of the step slopes.
For the upper bound use [the maximum at $k+1$](FIRST.md), then
the unrestricted shifted envelope. The largest one-fall start wins
uniquely by `single_winner`.

To count misses, prescribe a fall after $a=k-r$ rises. Write $r=N+g$,
$N\ge3$. The [one-fall criterion](FIRST.md) for $x+1=2^a d$ becomes

$$
 2^r-2^N<d<2^r,\qquad d3^{k-r}+1\equiv0\pmod {2^{N+L}}. \tag{1}
$$

Hold $k$ fixed modulo $2^{N-2}$. This fixes $3^{k-r}$ modulo $2^N$,
hence the required low $N$ bits of $d$. They give an odd residue.
Put ones in the next $g$ bits of $d$, so the interval in (1) holds.
For each $m\ge3$, $3^{2^{m-2}}=1+2^m u$ for odd $u$, by squaring
from $3^2=9$. Since $d$ is odd, adding $2^{m-2}$ to $k$ switches
the next bit of the left side of the congruence and leaves the lower
bits unchanged. Thus precisely one choice of the next $L$ binary
digits of $k$ makes (1) hold, independently of all higher digits.
The finite Lean bound needs just existence of a successful choice.

First split by parity. For $i=0,\ldots,j-1$ take $N=3+iL$.
The stride fixing the lower digits is $2^{N-2}=2B^i$.
Among the $B$ children of any surviving progression at most $B-1$
can still miss. Induction leaves at most $2(B-1)^j$ after $j$ rounds.
The starting condition keeps $a\ge0$ throughout. This proves the
claim, with no independence assumption on Collatz parity steps.

**From the finite theorem to the limit.** In a dyadic block
$2^H\le k<2^{H+1}$, choose $s=\lfloor(1-\epsilon)\log_2(H+1)\rfloor$,
$g=\lfloor(\epsilon/2)\log_2 H\rfloor$ and
$j=\lfloor(H-1)/L\rfloor$. For large $H$ the starting condition
holds and $2B^j$ divides the block length. The fraction missed
is at most $\exp(-j/B)=o(1)$, since $B=O(H^{1-\epsilon/2})$
and $j$ has order $H/\log H$. The relative lower error
$2^{-g}$ tends to zero and the upper ratio is at most $1+3^{-k}$.
The union of the exceptional sets has natural density zero. Indeed,
after any fixed starting block the proportions are uniformly small,
and the last partial block costs at most twice the same bound in a
prefix count. This proves the main consequence.

**Lean scope.** [DigitCover](../../lean/Collatz/DigitCover.lean)
proves a counting lemma for arbitrary prefix-dependent tests.
`choose_digits`, `hit_digit` and `near_count` give the single-fall
application. `close_count` includes the two inequalities at all
earlier offsets in one proposition. See [axiom checks](../../lean/fall_lengths_verification.txt).
Rebuild with `lake build Collatz.FallLengths` and
`lake env lean CheckFallLengths.lean` in `lean/`.

## 2. Overlapping positions give a stronger range

Here and below sample $k$ uniformly from $[2^H,2^{H+1})$ with
$H>L$. All probabilities are finite counts. Look only at the
following $m=H-L$ positions,

$$
 g+3\le r\le H+2-s .
$$

Denote by $E_r$ the event (1) at this position and by $Z$ the
number of these events which hold. These are distinct starts
because the first fall is at a different step in each case.
A zero value of $Z$ leaves all positions outside this range
untested. For example $2^k-1$ always works at $s=1$ and has $r=0$.

**Digit dependence.** The event $E_r$ specifies exactly one string
of $L$ bits of $k$, starting at bit $r-g-2$ (bit zero is the units
bit), as a function of all the preceding bits. Its probability
conditional on those preceding bits is $p=1/B$. By construction
the last used bit has index at most $H-1$. For successive tests at
gap $h\ge L$ each fresh success has conditional probability $p$.
For $1\le h<L$, conditional on all bits through the preceding test,
it has probability either zero or $2^{-h}$. The desired string is
already determined and $h$ of its bits remain free.

**An exponential exception bound.** In any $2L$ consecutive fresh
bits take $L$ tests starting in the first $L$ positions. Conditional
on everything before this group, the expected count is $Lp$. If
the first success is at a given position, condition also on the
digits through the end of that test. The expected count including
it and all the remaining successes is at most
$1+\sum_{h=1}^{L-1}2^{-h}<2$. Thus the conditional probability of
at least one success is at least $Lp/2$. Repeating on disjoint
groups from bit 1 upwards proves

$$
 \Pr(Z=0)\le (1-L/(2B))^{\lfloor(H-1)/(2L)\rfloor}. \tag{2}
$$

This proves uniformity up to **any** $s=s(H)\ge1$ with $2^s=o(H)$.
Choose $g$ tending to infinity so slowly that $B=o(H)$, for example
$g=\lfloor\frac12\log_2(H/2^s)\rfloor$. Then (2) tends to zero.
With fixed $s$ one can instead take $2^g$ of order $H/\log H$
and sufficiently small constant factor. The relative lower error is
then $O_s(\log H/H)$ with a power-saving exception bound in $H$.
These estimates come from a restricted range of positions, so the
end of this range is no upper limit on what arbitrary starts can do.

## 3. A Poisson law at the scale of the restricted test

**Theorem.** Allow $g\ge2$, $s\ge1$ to vary with $H$, with
$L=g+s\to\infty$ and $(H-L)2^{-L}\to\lambda$ finite. Then $Z$
converges in distribution to a Poisson random variable of mean
$\lambda$. In particular, the fraction of lengths with a success
in this range tends to $1-e^{-\lambda}$. This is an exact limiting
statement about the restricted search. It is only a lower bound
on the fraction admitting any hit.

**Separation.** Two hits at $r$ and $r+h$, $h>0$, with respective
odd factors $d,d'$, would require

$$
  3^h d\equiv d'\pmod{2^{r+s}}.
$$

If $3^h\le2^s$, then $d'<2^{r+h}<3^h d<2^{r+s}$ since
$3^h(1-2^{-g})>2^h$. This rules out the congruence.
If $3^h\le2^g$, then $3^h d/2^r$ lies strictly between
$3^h-1$ and $3^h$, and $d'/2^r$ lies strictly between
$2^h-1$ and $2^h$. The floors have opposite parity, again
impossible. In particular there are no pairs at distances
$1\le h\le R=\lfloor L/4\rfloor$ since
$3^h\le 2^{2h}\le2^{\max(g,s)}$ there.

**Factorial moments.** If $\lambda=0$ use $\mathbb E Z=mp$.
Otherwise $L=o(m)$. For each fixed $b\ge1$ sum joint probabilities
over increasing $b$-tuples of positions. Those with all gaps at least
$L$ have probability $p^b$ each. There are
$\binom{m-(b-1)(L-1)}b$ such tuples, giving a sum tending to
$\lambda^b/b!$. For a specified pattern with $c$ gaps less than $L$,
$c\ge1$, the first position and the positions immediately following
long gaps have at most $m^{b-c}$ choices and each costs probability
$p$. Sum over each short gap using digit dependence and separation.
The total for the pattern is at most

$$
 (mp)^{b-c}\left(\sum_{h>R}2^{-h}\right)^c
 \le (mp)^{b-c} 2^{-Rc}=o(1).
$$

There are only finitely many patterns for fixed $b$.
Consequently $\mathbb E\binom Zb\to\lambda^b/b!$ for every $b$.
For completeness, to recover $\Pr(Z=a)$ use the alternating
partial sums of
$\sum_{b\ge a}(-1)^{b-a}\binom ba \mathbb E\binom Zb$.
Even and odd truncations in $b-a$ give upper and lower bounds by
the binomial identity for each fixed $Z$. Pass to the limit for
each truncation and then let the truncation grow. Both bounds
converge to $e^{-\lambda}\lambda^a/a!$.

## 4. Scope, comparisons and checks

The [earlier many-climb theorem](../coordinated-climbs-2026-12-13/DENSITY.md)
has a longer horizon of order $\log k$ beyond the bit length
and many falls. Here the one-fall horizon is shorter and the
leading value of the **maximum** is asymptotically determined.
The [older two-climb construction](../landing-weights-2026-12-13/PEAKS.md)
allows the bit length to be chosen. Neither result implies the
other's quantifiers. The [literature comparison](LITERATURE.md)
explains why estimates for typical *starts* and the excursion
exponent over *all times* address different questions. The counting
argument uses elementary lifting and the standard factorial-moment
method. We found no need for a stochastic assumption about orbits.

Run `python3 near.py` and compare with [near.txt](near.txt).
The script checks all trajectories through 15 bits and offsets
through 7. It separately checks the exact conditional digit counts,
intersection bounds, separation and (2) for 20 choices of $H,g,s$,
up to $2^{20}$ bit lengths per case. The hit column counts all
successful positions, the pair column all unordered pairs of them
within the same length, and misses counts lengths with $Z=0$.
The tables check the formulas. The limiting laws follow from the
proofs above.
