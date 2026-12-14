# The earlier multiplier eventually stops improving

[Guide](../guide/ratio_law.md) ·
[Chapter 21](../lean/book/Chapter21.html) ·
[Earlier-arrival test](first_winners.md) ·
[First meetings](late_rivals.md)

Use the shortcut map $T$. Draw the $n$ parity bits independently
with probability $p$ of an odd step, $0<p<1$. Equivalently use
the $2^n$ starts $0\le x<2^n$ with weight $p^h(1-p)^{n-h}$,
where $h$ is the number of odd inputs. Put $z=p/(1-p)$,
$\kappa=\log_2 3$ and $\alpha=1/\kappa$. Lean uses the odds $z$
and the drift $p\kappa-1$.

For a word $w$ and its least endpoint $Y$, put $H=3^{h(w)}$.
Let $B$ be $2^n$ times the best multiplier arriving at $Y$
strictly before $n$, with $B=0$ when $n=0$. Define
$$
 b(w)=\begin{cases} B/H & w\text{ wins},\\
                      1 & \text{otherwise}.\end{cases}
$$
The [winning test](multiplier_order.md) is against all
arrivals by the deadline, breaking ties by smaller start.
For a table of $M$ complete binary periods, copy $j$ of $w$
is first at its endpoint precisely when
$(j+Y/H)/M\ge b(w)$, for $0\le j<M$. The losing case
uses $Y/H<1$.

## A monotone ratio with a fixed lower bound

**Theorem (Lean).** Under appending letters $b$ never decreases.
For a nonempty winner $2/3\le b<1$. If $b$ has just increased
on a winner, a live earlier path attaining $B$ exists. After
aligning the two clocks at their common endpoint, the paths
meet there for the first time.

The earlier path can take the same next step. The two
multipliers change by the same factor. This argument works
at any lift of the word by the [periodicity of $B$](first_winners.md#a-whole-interval-of-copies).
A loss is permanent. A nonempty winning word begins with
a rise. Dropping it gives an earlier path of ratio $2/3$.
Choose a best earlier path and use the winning representative
at that earlier deadline. If the last parities agree, the
last step can be cancelled by injectivity on that branch.
Its ratio was already available one step earlier. This
also excludes any meeting at an earlier aligned time.
An empty earlier path is allowed. See [RisingFloor](../lean/Collatz/RisingFloor.lean)
and [FixedRatio](../lean-mathlib/CollatzAnalysis/FixedRatio.lean).
In particular `changes_example` checks the successive
ratios $2/3,64/81,524288/531441$ at steps $1,12,19$
from $239$, constant in between.

## The last change has an exponential tail above the threshold

Let $b_n$ evaluate the prefix of length $n$. Define
$$
 F_m=\lim_{n\to\infty}\Pr(b_m=b_n).
$$
Here $n\ge m$. The finite events decrease in $n$ because
$b$ is nondecreasing. Under the usual infinite independent
bit law, $F_m$ is the probability of no further changes
after $m$. Lean works directly with the decreasing finite
probabilities and their infimum (`frozen`, `share`).

**Theorem (Lean).** $F_m\to1$ for all $0<p<1$. For
$p>\alpha$ there are $C>0$ and $0<a<1$ such that
$$
  1-F_m\le Ca^{m+1}.
$$
Indeed use the same parameters $r,\rho,J,\beta$ as in
[the proof for losses](late_rivals.md#from-first-meetings-to-first-losses),
where we write $\beta$ for the combined base `SavingRate.b`.
Take $\beta\le a^5<1$. We can take
$C=(9+\exp r)/(1-a)^5$.

**Proof.** At or below threshold, the chance of still winning
at $m$ tends to zero, and $1-F_m$ is no greater. For positive
drift the [first-loss bound](late_rivals.md) is
$5(n+1)^4\beta^n$. We need a second estimate since $b$ can
change on a word that **still wins**. Let $v$ be a live
earlier rival attaining $B$, $s=|v|$, $d=n-s$ and
$k=h(w)-h(v)$. The ratio bound gives
$$
  2^d<3^k\le \tfrac32 2^d<2^{d+1},\qquad 1\le k\le d.
$$
We count words with this improvement for each $s$ in two
ways. Use $2^{|w|}Y=3^{h(w)}x+C(w)$ and write $\mu$ for word
probability.

1. **Small savings.** Write $w=Pu$ with $|P|=d$. The aligned
   words $u,v$ have the first-meeting property. Both $w,v$
   are ballot words, meaning every prefix has multiplier
   at least one. Hence $3C(w)\le n3^{h(w)}$ since at each
   rise $C/3^h$ increases by at most $1/3$. From
   $2^d C(u)\le C(w)$ and the bound on $3^k$ we still get
   $C(u)\le n3^{h(v)}$. The same holds for $C(v)$.
   Thus the old offset range $|c|\le n3^d$ after division
   by $3^{\min(h(u),h(v))}$ suffices. Also
   $\mu(w)\le\sqrt{\mu(u)\mu(v)}$, by $k\le d$ and the
   prefix factor. The same first-meeting bound gives
   $4(n+1)^3 6^d\rho^s$.
2. **Large savings.** Cut instead at equal rise counts,
   $w=Pu$ with $h(u)=h(v)$. Put $m'=|P|$. Since $P$ is
   ballot, $2^{m'}\le3^k<2^{d+1}$, so $g=d-m'\ge0$.
   Its log multiplier in bits is at most $g+1$. The quotient
   $\lfloor C(u)/3^{h(u)}\rfloor$ still has fewer than or
   equal to $(n+1)2^g$ possible values, since
   $2^{m'}C(u)\le n3^{h(v)}2^d$. That quotient and the fixed
   data recover $u$ as in [the packing proof](surviving_words.md#packing-words-by-their-winners).
   The cost of the extra unit in the prefix score is at
   most $\exp r$. The bound is
   $e^r(n+1)^2\max(\lambda,2(1-p)e^r)^d$ where
   $\lambda=(1-p)e^r+p e^{-r(\kappa-1)}$.

Use the small-savings estimate if $Jd\le s$, the other
one otherwise. Summing over $s$ gives $(4+e^r)(n+1)^4\beta^n$.
Add the loss bound and sum from $m+1$ using
[the sequence estimate](late_rivals.md#a-reusable-error-bound-for-sequences).
See [MarginCode](../lean/Collatz/MarginCode.lean),
[RivalCount](../lean-mathlib/CollatzAnalysis/RivalCount.lean)
and [ChangeCost](../lean-mathlib/CollatzAnalysis/ChangeCost.lean)
through `change_bound`. The error is `frozen_error`
in [FixedRatio](../lean-mathlib/CollatzAnalysis/FixedRatio.lean).

## One bound even for discontinuous tests

**Theorem (Lean).** For every $f:[0,1]\to[0,1]$ the limit
$\nu_p(f)=\lim_n\mathbb E_p f(b_n)$ exists and
$$
  |\mathbb E_p f(b_m)-\nu_p(f)|\le1-F_m .
$$
The bound holds simultaneously for all such $f$. The two
finite tests agree whenever the two ratios agree, so the
finite means form a Cauchy sequence with this modulus.
In `stable_test` the test can additionally depend on the
**entire** word, kept fixed in both evaluations. This
distinction matters when the other input to the test is
the height reached at a later time. See
[RatioTests](../lean-mathlib/CollatzAnalysis/RatioTests.lean).

## A discrete law with a short list of candidates

**Theorem (Lean).** The limiting tests are given by a
probability distribution on the list
$$
 1,\qquad 2^d/3^k\quad(d,k\ge1,\ 2^d<3^k\le3\cdot2^{d-1}).
$$
The mass at one is $1-\sigma(p)$ where $\sigma(p)$ is
[the limiting winning probability](surviving_words.md).
For every $m\ge1$, a list of at most $m+1$ candidates
suffices with omitted mass at most $1-F_m$.

For each $d$ there is at most one possible $k$ since
$2^d<3^k<2^{d+1}$. This gives at most $m$ winning values
at depth $m$. Let $S_m$ contain one and the candidates
through $d=m$. Lean also permits a dummy value zero for
a missing $k$, always of mass zero by the lower bound.
Use the previous theorem with equality tests to define
$\nu_p(b)$ at individual points. For each finite set,
summing the weighted point masses gives the limit restricted
to the set. The contribution from outside $S_m$ at any
later time requires a change since $m$. Thus
$$
  0\le\nu_p(f)-\sum_{b\in S_m}\nu_p(b)f(b)\le1-F_m .
$$
Take $f=1$ for total mass. The atom at one follows by
the definition of losing. In particular for $p>\alpha$
some $b<1$ has positive mass, while for $p\le\alpha$
the entire mass is at one. See [RatioAtoms](../lean-mathlib/CollatzAnalysis/RatioAtoms.lean)
(`ratio_pair`, `candidate_count`, `test_clip`,
`atoms_total`, `atom_one` and `live_atom`).

This is a short list of **values**. It need not give a
fast algorithm for computing the corresponding probabilities.

## Context and scope

The comparison with the [saved-steps paper, §6 and Appendix A](https://rstation.ai/problems/collatz/papers/187/v1)
is as for the [first-meeting argument](late_rivals.md#checks-and-literature).
The extra step here controls subsequent improvements by
paths with a **smaller** multiplier, even if the main path
never loses. The monotone ratio in [the earlier power limit](power_limit.md#ordering-the-competitors)
came from a different priority order. It had no quantitative
bound on its late changes. The distribution here concerns
independent parity bits. In particular, a conclusion with
probability one gives no such conclusion for all ordinary
positive integers.