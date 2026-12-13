# A universal cost per fall with a forbidden interval

Write $S=27\mathbb N_0+20$, $L$ for the first positive visit to $S$
or 1 and $E=E(x)$ for the number of even inputs up to that visit,
including the initial value and excluding the endpoint. Put
$\alpha=\log_3 2=1/\kappa$, where $\kappa=\log_2 3$.

## Theorem

For $x\in S$ let
$$
 R(x)=(4L(x)+1)^\alpha-4,\qquad
 U(x)=\frac{16}{9}\left(\frac34\right)^{E(x)}(x-2).
$$
Then exactly one alternative holds,
$$
 \boxed{R(x)=U(x)\qquad\text{or}\qquad R(x)<\tfrac23 U(x).}
$$
The result covers both exceptions landing at 1. One always has
$E(x)\ge1$. The [two envelopes](HEIGHTS.md) are the cases of
one and two falls at equality. For $E=1$ the expression $U+4$
is $4(x+1)/3$. For $E=2$ it is $x+2$.

The [finite part](../../lean/Collatz/LandingCost.lean) uses no
Mathlib and counts the even inputs on the actual shortcut orbit.
[Cost.lean](../../lean-mathlib/CollatzAnalysis/Cost.lean) imports
these facts. Its `landing_fall_bound` proves the displayed dichotomy
with no external hypothesis. See the [elementary checks](../../lean/landing_cost_verification.txt)
and [Mathlib statements and checks](../../lean-mathlib/verification.txt).

## Why exactly this shift?

Use the [grade weights](HEIGHTS.md#proving-the-second-line)
$W=8,12,18,27$. At a final arrival in $S$ use weight 8.
Set $H(v)=W(v)(v+1)-54$. Before visiting residue 26 the residue
table gives
$$
 H(Tv)\le
 \begin{cases}
 H(v), & v\ \text{odd},\\
 \frac34 H(v), & v\ \text{even}.
 \end{cases}
$$
Indeed, on a fall the unshifted product is at most
$\frac34 W(v)(v+1)+27/2$. The affine map on the right fixes 54.
At the start $H(x)=18(x-2)$.

Track the residues $20,10,2,1,17,26$. At the first five one of
two things happens. A step preserves the indicated inequality as
an equality, stays in this list and does not enter $S$. Or a fall
gives $H(Tv)<H(v)/2$, with the terminal weight if applicable.
The latter estimate saves a factor strictly better than $2/3$
relative to the allowed $3/4$. These claims are a 54-residue check
in `LandingCost.local_bound`. If the jump ends at 1 then $R<0$.

## The last part

If the path reaches residue 26, let $z$ be its first such state.
Write $z+1=2^r q$ with $q$ odd. Thus $27\mid q$. The last
$r+2$ steps are $1^r0b$ for $b\in\{0,1\}$ and
$4L(x)+1=3^{r+b}q$. There are exactly $2-b$ falls still to charge.

Compare $(4/3)^{2-b}R$ with $8H(z)/81$.

* For $b=1$ and $q=27$ the quantities are equal because $27^\alpha=8$.
* For $b=1$ and $q>27$ we have $q\ge81$, so
  $q^\alpha\le16q/81$. The first quantity is strictly below
  two thirds of the second.
* For $b=0$, $q^\alpha\le8q/27$ suffices for the same strict inequality.

If the path lands without reaching 26, the terminal value $y\in S$
must be at least 47. The two immediate predecessors of 20 are 13
and 40, both of residue 13, which requires an earlier visit to 26.
Here
$$
 (4y+1)^\alpha-4\le\frac8{81}\bigl(8(y+1)-54\bigr).
$$
For $4y+1\le243$ use $243^\alpha=32$. Above that use
$(4y+1)^\alpha\le(32/243)(4y+1)$. This path must already have
made one of the strictly cheaper steps because it left the list
or arrived directly in $S$.

Propagating these estimates backwards gives
$(4/3)^E R\le8H(x)/81$, with the stated strict improvement
whenever equality fails. This proves the theorem. In the equality
case the proof also gives $4L(x)+1=3^{a+2}$ for some $a\ge2$.

## Relation to the earlier methods

[The landing valuation identity](../landing-weights-2026-12-13/README.md)
charges the odd excess to the ternary valuation at the endpoint.
The present inequality keeps the **absolute height** and all even
inputs, including the last two steps. The subtraction of 54
incorporates the affine corrections exactly along the extremal paths.
The gap is a pointwise conclusion on actual integers. The hitting
section comes from [Monks et al., Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22).
This is a statement about one jump. Bounds on several jumps
need a compatibility argument, as [the two-climb examples](SHORTEST.md)
show.

## All equality cases

Take any $d\ge0$. For $x\in S$ we have $E(x)=d+1$ and $R(x)=U(x)$
**if and only if**, for some $n\ge0$,
$$
 a=2\cdot3^d(3n+2),\qquad
 w=\frac{2^a-1}{3^{d+1}},\qquad x=2+9\cdot4^d w.
$$
The first-return word is $(01)^d1^a01$ and $4L(x)+1=3^{a+2}$.
In particular every positive fall count occurs at equality at
arbitrarily large starts. The first examples are as follows.

| Falls | $a$ | Start | Landing |
|---:|---:|---:|---:|
| 1 | 4 | 47 | 182 |
| 2 | 12 | 16382 | 1195742 |
| 3 | 36 | $2+16(2^{36}-1)/3$ | $(3^{38}-1)/4$ |

To prove necessity, insert the terminal power supplied by the gap
theorem and clear denominators. This gives
$$
 3^d(x-2)=3\cdot4^d(2^a-1).
$$
Write $x=2+9v$ with $v\equiv2\bmod 3$. By coprimality $4^d\mid v$,
so $v=4^d w$ where $w\equiv2\bmod3$. Then $2^a=1+3^{d+1}w$.
Reduction modulo 3 forces $a$ even. By induction,
$4^{3^d}=1+3^{d+1}u$ with $u\equiv1\bmod3$, since cubing keeps
the first nonzero digit. Raising to the power $j$ gives
$(4^{3^d j}-1)/3^{d+1}\equiv j\bmod3$. Thus every additional factor
of three required from $2^a-1$ forces another factor of three in
$a/2$. At the last stage we need $a/(2\cdot3^d)\equiv2\bmod3$,
as claimed. The same calculation gives integrality and the correct
residue of $w$ for every displayed parameter pair.

Conversely, one pair `01` multiplies $x-2$ by $3/4$. The first
$d$ pairs are legal since each input has the form $2+4v'$ with
$9\mid v'$ and $v'>0$. Its next two states are $1+2v'$ and
$2+3v'$. Neither is a stop. This leads to $z+1=3\cdot2^a$.
The first two rises reach residues 17 and 26. The run ends at
$3^{a+1}-1$, with $3^{a+1}\equiv3\bmod4$. The next two steps
have parities `01` and give the asserted landing. Substitution
gives equality.

## The gap is sharp

Set $m=18n+11$ and $x=2^m-3$. Because $2^m\equiv23\bmod27$,
$x\in S$. The first three steps `100` visit residues 17, 22 and
11 and end at $3\cdot2^{m-3}-1$. Apply the preceding climb with
$a=m-3$. The whole word has three falls and $4L(x)+1=3^{m-1}$.
Consequently
$$
 R(x)=2^{m-1}-4=\tfrac23U(x)-\tfrac32 .
$$
This shows that no constant smaller than $2/3$ works uniformly
off the equality families, even if we insist on exactly three falls.

[Extremal.lean](../../lean/Collatz/Extremal.lean) proves the
arithmetic progression, return times, endpoints and fall counts,
including the three-fall example. See the [checks](../../lean/extremal_verification.txt).
[Family.lean](../../lean-mathlib/CollatzAnalysis/Family.lean)
proves `equality_iff`, `every_fall_count`, `near_gap` and `optimal_gap`.
No external number-theoretic hypothesis is used.
