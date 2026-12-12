# Joint binary and ternary valuations at separated visits

Use the finite paths, event count $m$, shortcut time $N$ and base-two
logarithms of [TRANSITIONS.md](TRANSITIONS.md). Put $\kappa=\log 3$ and
define, for $w>0$,

$$
 \Lambda(w)=v_2(w)+\kappa v_3(w).
$$

This is the logarithm of the largest divisor of $w$ supported on 2 and 3.
Use the following marks $(y,c)$ in chronological order.

* At the start $y$ of each maximal nonempty block of 101 returns use $c=7$.
* At the first value $y$ of residue 26 in each return visiting that
  residue use $c=1$, including when $y$ is already even.
* Optionally mark up to $d$ distinct positions $y$ in $S$ with $c=7$
  where neither adjacent return in the segment has word 101. Missing
  neighbors at the endpoints impose no condition.

**Theorem.** For fixed $m,d$ and every $\epsilon>0$, uniformly over
the paths from $x\in S$ and the optional positions,

$$
 \sum_{(y,c)}\Lambda(y+c)
 \le (1+\epsilon)\log x+O_{m,d,\epsilon}(1). \tag{1}
$$

In particular one can always count $\Lambda(x+7)$ by using at most
one optional mark. The binary parts alone include the $3r+j$ of
[the first estimate](TRANSITIONS.md), even if the segment ends partway
through a longer 101 block. A start with $x+7=2^a3^b$ and $b\ge3$
shows sharpness of the coefficient one. The additive constant is
ineffective.

## Proof

Use the stretches and notation from [the arithmetic estimate](TRANSITIONS.md).
A mark of the first type spans its whole 101 block. A mark at 26 spans
its consecutive odd loops. Optional marks have length zero. Write $n$
for stretch length and $h$ for its odd count. Thus $h\ge 2n/3$, and

$$
 y+c=2^n u,\qquad T^n y+c=3^h u
$$

with $u$ a positive integer. Except possibly at the last mark,
$v_2(u)\le2$. At 26 the exit is even. At an $S$ mark, an additional
101 return is forced precisely when the new value plus seven is
divisible by eight. This follows from the 101 branch and parity coding.
If another mark follows, the segment continues past this endpoint and
the additional 101 would contradict the mark rules.

Suppose (1) fails on a sequence with $x\to\infty$. Pass to a
subsequence fixing the number and types of marks and making each
$\Lambda(y+c)$ bounded or tending to infinity. Keep exactly those
tending to infinity, numbered $i=1,\ldots,s$. Dropped marks cost $O(1)$
in (1) and have bounded length. The initial path and the intervening
paths have bounded affine slope and additive term by the connecting
path estimates. In particular $y_1+c_1\ll x$ if present, settling
$s\le1$.

For $s\ge2$ the intervening word after stretch $i$ has length $t_i$
and odd count $b_i$. As in the first proof,

$$
 2^{t_i+n_{i+1}}u_{i+1}=3^{h_i+b_i}u_i+C_i,
 \qquad 0<|C_i|\ll 2^{t_i}. \tag{2}
$$

Indeed the word between distinct kept stretches is nonempty. The
optional marks cannot touch a 101 return, and any 26 mark is followed
by the even exit. For $C_i=0$ this word would carry $-c_i$ to
$-c_{i+1}$ with the prescribed parities. The two negative cycles are
disjoint. Starting from $-1$ forces an odd first step, and a return
from $-7$ to itself requires whole copies of 101. Both possibilities
violate the exit conditions, even after dropping marks.

Put $l_1=0$, $l_{i+1}=l_i+t_i+n_{i+1}$,
$E_i=\sum_{a=i}^{s-1}(h_a+b_a)$ and $Z_i=2^{l_i}u_i3^{E_i}$.
Then $Z_{i+1}-Z_i=2^{l_i}C_i3^{E_{i+1}}$. Take $Z_1$ and the
consecutive differences at infinity, and **all coordinate forms at
both 2 and 3**. The product of the local absolute values is exactly

$$
 u_1 2^{-l_s}\prod_{i<s}|C_i|\prod_{i=1}^s
 2^{-v_2(u_i)}3^{-v_3(u_i)}
 \ll x\,2^{-\sum_i\Lambda(y_i+c_i)} .
$$

Here $u_1\ll x2^{-n_1}$ and the powers $2^{t_i}$ in (2) cancel
against the corresponding factors of $2^{l_s}$. The three lists
of forms are fixed and independent at each place. The same height
bound $H_{\rm pr}(Z)\le x^{C_m}$ follows from $N\ll_m\log x$.
A violation by an unbounded additive amount gives product at most
$x^{-\epsilon/2}$ eventually. The [rational Subspace Theorem](../../research_report/sections/paper173_algebra.tex)
with exponent $\epsilon/(2C_m)$ gives a fixed nontrivial rational
linear relation on a subsequence.

To exclude that relation it remains to prove separation when some
kept lengths stay small. We have

$$
 v_2(Z_{i+1})-v_2(Z_i)
 \ge t_i+v_2(y_{i+1}+c_{i+1})-2.
$$

If the right side stayed bounded on a subsequence, $v_3(u_{i+1})$
would tend to infinity there because the next mark was kept.
Also $h_i+v_3(u_i)\to\infty$, since mark $i$ was kept,
$v_2(u_i)\le2$ and $h_i\ge2n_i/3$. Thus (2) forces $v_3(C_i)$
to tend to infinity, impossible for a bounded nonzero integer.
All binary gaps therefore tend to infinity. In a fixed relation
the first nonzero term has uniquely smallest binary valuation,
a contradiction. This proves (1).

## Return to the shift by 45

Let $J_0,J_1,\ldots,J_p$ be a segment for either
[compressed map](RUN.md) starting in its retained set, with the
corresponding ordinary $F$ path starting at $J_0$. Use only genuine
returns through $F(J_p)$, stopping before any terminal jump to 1.
Thus the ordinary shortcut start is $x=27J_0+20$. Count $m$ on this
**full** path, including returns skipped by normalization.

For each maximal nonempty block of guarded edges in the segment, take
its first input $J$. Then

$$
 \sum_J\Lambda(J+45)\le (1+\epsilon)\log(J_0+45)
       +O_{m,\epsilon}(1). \tag{3}
$$

The final block may be cut short. One may also include in the sum
the charges in (1) from all actual events outside the 101 blocks
used for (3).

Indeed $K_i=F(J_i)$ follows the ordinary path. From $K_i$ to
$K_{i+1}$ there are zero or more decreasing returns followed by
one return from a source kept or replaced with the same image.
A 101 return is increasing, so it can only occur last in this
interval. If its source is $A(w)=8w-1$, normalization gives
$J_{i+1}=B(w)$, where $B(w)=1536w-45$. The image is $9w-1$.
If another 101 follows, then $8\mid w$ and the next edge is guarded.
Conversely a guarded input $J_i=B(8q)$ gives $K_i=A(9q)$, so the
corresponding interval is one 101 return. The initial return from
the retained $J_0$ cannot be 101 by its residue modulo eight.

Consequently distinct guarded blocks correspond to distinct actual
101 blocks, missing at most one initial return from each. For a
guarded entry $J=B(w)$ put $Y=27F(J)+20$. Then

$$
 J+45=2^9\cdot3w,\qquad Y+7=3^5w.
$$

If $y$ is the corresponding actual block start,
$Y+7=(9/8)^e(y+7)$ for $e=0$ or $1$. Hence
$\Lambda(J+45)=\Lambda(y+7)+9-4\kappa+e(2\kappa-3)$.
Summing this bounded difference over at most $m$ blocks proves (3).

## A family with little room for a second large run

Start at $J_0=B(8^a3^b u)$ with fixed positive $u$, $8\nmid u$,
$3\nmid u$ and $a,b\ge0$. Start the actual comparison at
$x=27F(J_0)+20$, so

$$
 x+7=3^{5+b}8^a u,\qquad
 X+7=3^{5+b}9^a u
$$

at the start and after the first $a$ copies of 101, respectively.
Take a segment containing those copies and at most a fixed number of
further events. As $a+b\to\infty$, the initial mark alone accounts
for $\log x+O_u(1)$ in (1), including $a=0$ by the optional rule.
The sum of all later event charges is $o(a+b)$. Uniformly for **all** subsequent
$S$ positions $z$ strictly after $X$, we also have
$\Lambda(z+7)=o(a+b)$. Indeed a singleton can be chosen as one further
optional mark, uniformly in its position. A point within or at the
end of a later 101 block has charge at most $2\kappa/3$ times that
at the block start, by the exact multiplier $9/8$ per return.
The exclusion of $X$ itself matters since its ternary valuation
can be large.

In particular every later compressed state $J=B(w)$ whose $F$ image
is strictly after $X$ on this path has $\Lambda(J+45)=o(a+b)$.
The peak from $X$ onward is at most $X^{1+o(1)}$ by the connecting
path bounds and the $o(a+b)$ remaining selected steps. The fixed
event count leaves the number of intervening contracting returns
unrestricted. These statements give neither a deadline for descent
nor a bound on the number of hidden events.

The [Williams coordinates](../related-work-notes-2026-12-12/04-williams.md)
track the two valuations of a single odd run. Here they enter one
inequality across separated visits with two different shifts. The
[report's pointwise post-ascent estimates](../../research_report/sections/december_individual.tex)
also use coordinate forms at both finite places, for repeated factors
and closeness to rational centers after a prescribed ascent. Estimate
(1) allows arbitrary starts and controls a sum over a fixed number
of events. The [effective run counts](../../research_report/sections/paper173_effective_runs.tex)
for a particular tail family concern a different clock and supply
explicit constants there.


[Finite checks](check_joint.py) verify the product identity and the
gap estimates on actual paths with optional marks, including after
dropping alternate marks. They also check the two arithmetic alignments
of the guard. Run `python3 -B check_joint.py` beside
[check_transitions.py](check_transitions.py).
