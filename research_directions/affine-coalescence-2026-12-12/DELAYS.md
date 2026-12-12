# Unbounded delay of smaller-S mergers after the prescribed exit

An arbitrary additional run of odd steps can be included in the
[earlier obstruction](../survivor-constraints-2026-12-12/EARLY.md).
This is important when seeking a pointwise proof. **No function
of the number of initial returns alone can bound the meeting time**
on the designated stress progressions. This includes every fixed
choice of that number, even if the incoming length is unrestricted.

## Theorem F

Use $S=20+27\mathbb Z_{\ge0}$ and shortcut time. Fix $h\ge15$,
$u\in\{1,2\}$, $n\ge0$. Take the entire progression of positive $x$
with
$$
 X=20+u3^{17},\qquad x\equiv X\pmod{3^{18}},\qquad
 \text{actual prefix }(111100)^h0000011\,1^n.
$$
One may specify any additional finite binary continuation as well.
Put $A=6h+7,\ B=4h+2$. Count all meetings
$$
 T^a x=T^b y,\qquad 0\le a\le A+n,\quad b\ge0,\quad 0<y<x,\quad y\in S .
$$

* For **every** such meeting the excess of odd inputs
  $o_b(y)-o_a(x)$ is at least $\max(21,v_3(x-X)-2)$.
* For fixed parameters the relative natural density of starts with
  any such meeting exists and is below 0.009 for $u=1$, below 0.024
  for $u=2$. These bounds are independent of $h,n$ and the further
  binary word. The source clock still stops at $A+n$.
* The same upper bounds hold as limsup bounds in blocks
  $[2^l,2^{l+1})$ for moving $h,n$ with $h+n\le l/2000$, without
  additional continuation. Thus, even choosing $h=15$, there are
  infinitely many actual integers requiring more than
  $\lfloor(\log_2 x)/2000\rfloor$ source steps for any smaller-$S$
  merger. This is a lower bound on a certificate time, with infinity
  allowed.

This computer-assisted proof uses the previous finite anchor scan
and residue weights. The new [checker](check_delays.py) treats all
$n$ at once. Details of the changes are given below.

## 1. Remove the variable run from the inverse path

Write $\lambda=3^B/2^A$, $\alpha=2135/2176$. The actual exit
$z=T^A x=\lambda(x+65/17)+\alpha$ satisfies $z>x$ since
$\lambda\ge3^{62}/2^{97}>2$. The extended endpoint is
$$
 z_*=(3/2)^n(z+1)-1.
$$
Pad any meeting forward to $z_*$ on both arms. The odd excess is
unchanged. From $z_*$ read the incoming arm backwards with letters
$E(v)=2v$, $O(v)=(2v-1)/3$. Every intermediate value is a unit
modulo 3 since the incoming arm starts in $S$. At least $n$ odd
inversions are required. Otherwise even applying all the available
odd inversions with no doublings would leave a value at least $z$.

Stop at the first $n$ odd inversions (immediately for $n=0$).
If there have been $e$ doublings the value there is
$$
 2^e(z+1)-m,\qquad 1\le m\le 2^e. \tag{7}
$$
Indeed evaluating the inverse letters at $-1$ gives $-m$.
On absolute values the two operations are doubling and
$m\mapsto(2m+1)/3$, which preserves the lower bound 1 and never
increases a value at least 1. Integrality of (7) gives integral $m$.
All inverse steps on $-1$ are integral too, since a reduced denominator
divisible by 3 would persist. Thus $-m$ reaches $-1$ with exactly $e$
even inputs. Once at $-1$ it stays there. This is only a necessary
condition and may be relaxed. In the finite test, if a positive
magnitude exceeds $2^e$ with $e$ halvings left it can never fall to
1, since odd forward steps on negative integers do not decrease
the magnitude. Between halvings the magnitude strictly increases
unless it is 1. This proves termination and completeness of that test.

At inverse depth $n+j$, let $k$ be the number of odd inversions
**minus $n$** so far. For $j\ge e$ write the value as
$$
 \rho(x+65/17)+s/17,\quad \rho=2^{j-A}3^{B-k},\quad
 w=2j-8-3k=2(j-A)+3(B-k).
$$
At entry $j=e$, $k=0$ and
$$
 s=4311\cdot 2^{e-7}-17m. \tag{8}
$$
Subsequent updates to $(s,w)$ are $(2s,w+2)$ and
$((2s-17)/3,w-1)$. Since $v_3(x+65/17)=4$, up to $k\le B+3$
the centers are 3-adic units. At depths $j\ge7$ after entry they
are ordinary integers. These facts include the case $n=0$.

## 2. A bound uniform in the entry point

On a path with unit centers after entry, for $j\ge\max(e,14)$,
$$
 w\ge-2,\qquad -268\,2^{w/2}\le s\le540\,2^{w/2}. \tag{9}
$$
For $e\le14$ the checker injects every entry (8) passing the
negative path test at its own depth and propagates both inverse
choices. There are 16 pairs at depth seven and 304 at depth 14.
All the latter pass (9). For $e>14$ the entry itself passes (9)
since $0<s<4311\cdot2^{e-7}$ and $4311/8<540$.

Doubling preserves both normalized bounds. An odd inversion
preserves the upper bound by $\sqrt8/3<1$, and preserves the lower
bound when the new weight is at least $-2$ by
$268\sqrt8/3+34/3<268$. A first violation of the weight bound
would have $w=-3$ at $j\ge15$ with $|s|\le201$, by applying one
odd inversion to the preceding bounds at $w=-2$.

Here the new arbitrary-depth calculation matters. Reverse a candidate
integer center by the unique rule
$$
 R(s)=s/2\ \text{if even},\qquad R(s)=(3s+17)/2\ \text{if odd}.
$$
After $t$ reversals with $o$ odd inputs a valid path must match
one of the following roots at $v=R^t s$.

1. A depth-seven pair $(v,k_0)$ from the 16 pairs if entry was
   at or before seven. The candidate has $j=t+7$, $k=o+k_0$.
2. A later entry at some $e\ge8$ with
   $2135\cdot2^{e-7}\le v<4311\cdot2^{e-7}$ and
   $17\mid4311\cdot2^{e-7}-v$. Then $j=t+e$, $k=o$.
   For this test we even allow negative paths that have not been
   verified. The lower endpoint bounds the loop over $e$ for each $v$.

For every unit $|s|\le540$ the checker follows $R$ to the first
repeat. A root on the cycle is available also after any number
of circuits, each adding period $P$ to $j$ and $2P-3o_{\rm cycle}$
to $w$. All encountered gains at roots are nonnegative. Positive
gains are checked through weight zero, and zero gains permit all
later circuits. This excludes the first violation above. Furthermore
at $j\ge14$ with $-2\le w\le0$ and $s\equiv340\pmod{27}$, the only
possibilities from (9) are
$$
 (s,j,w)=(-173,16,0)\quad\text{or}\quad(-65,7+6i,0).
$$
The finite test has an explicit abort if a required repetition
is not found. Thus (9) and the terminal list hold for arbitrary lengths.

## 3. The reference integer and the incoming clock

Through $j=A$ we have $k\le B$, since the first $k=B+1$ there
would have $w\le-3$ after entry, contradicting (9). Before entry
$k<0$. If the incoming path ends at $n+j<n+A$, it has already
passed entry. Its terminal $s$ must be $340\bmod27$ since the
first term has valuation at least four. At $j<14$ all 38 short
tests at $h=15$ give slope greater than one and value at least
100 at $x=100$. The slope increases with $h$. At $j\ge14,w\ge1$,
(9) gives a lower bound $\rho(x-12)\ge\sqrt2(x-12)>x$,
using $\rho=2^{w/2}(3/\sqrt8)^{B-k}$. The two remaining terminal
types give exactly the earlier exclusion. The first has slope
above 24, and the second gives
$(81/64)^{h-i}(x+65/17)-65/17$ with $i<h$. Thus the padded
incoming path has length at least $n+A$.

Evaluate the inverse prefix of length $n+A$ with $X$ substituted for
$x$ in the affine expression for $z_*$. With $D=B-k\ge0$ this gives
an integer $Q$ satisfying
$$
 3^D(X-12)\le Q<3^D(X+5). \tag{10}
$$
Indeed the displacement from the actual value is $3^D(x-X)$.
The lower bound after entry follows from (9) at $w=3D$. If entry
is still ahead, the center is positive since applying at most $n$
odd inversions to $(3/2)^n(\alpha+1)-1$ leaves at least $\alpha$,
and inserting doublings can only increase it. For the upper bound
drop the negative constants in the inverse letters and use
$65/17+(\alpha+1)/\lambda<5$.

If the odd excess $q$ is at most $v_3(x-X)-3$, the terminal value
after the same substitution is an integer $Y\equiv20\bmod27$.
The suffix from $Q$ is integral by persistence of denominators
and is positive. If the terminal slope $\rho$ is at least one then
$Y=y-\rho(x-X)<X$. Otherwise $Y< X+5$ by the same upper estimate,
so $Y\le X$ by membership. The
[anchor calculation](../survivor-constraints-2026-12-12/CHECKS.md)
for (10) gives only $Y=X$, $D=0$, with zero suffix length. This
forces $y=x$. Thus $q\ge v_3(x-X)-2\ge16$.

## 4. The unrestricted density certificate

We spell out the substitutions in the
[earlier density proof](../survivor-constraints-2026-12-12/DENSITY.md).
At the first $k=B$, after entry, (9) gives $j=A+\ell$ with
$\ell\ge-1$. The reference value lies between $2^\ell(X-12)$
and $2^\ell(X+5)$ by the same bounds. Cut at the first $k=B+15$,
at actual inverse time $n+A+r$. With $R_r=2^r/3^{15}$ the value
is $v+R_r(x-X)$ where $v$ is odd, integral and prime to 3, and
$$
 r\ge14,\qquad R_r(X-900)\le v<R_r(X+5).
$$
The lower estimate subtracts at most
$2^{-\ell}((3/2)^{15}-1)<888$ in normalized units as before.
The same estimates hold at the actual input.

The $r$ intervening letters from $Q$ to $v$ still give $T^r v=Q$,
with $D+15$ odd inputs. Thus for $w'=v-9u2^r$ the signed window,
the oddness and unit tests, $D=o_r(w')-15$, and
$8\cdot3^D\le T^r w'\le25\cdot3^D$ are unchanged.
For $14\le r\le35$ the point $Q$ is after entry, since
$D\le r-15<B$. Replace the old center test by
$$
 s=17T^r w'-405\cdot3^D,\qquad s^2\le540^2\,8^D
$$
and the two root tests in Section 2 at depth $A\ge97$, $A\equiv1\bmod6$,
weight $3D$. A cycle with positive gain requires solving a single
linear equation for its number of circuits. At zero gain the checker
relaxes the depth restriction for a matching weight.
For $36\le r\le40$ we use the previous relaxed test unchanged.

There are no candidates below $r=27$. At least six further odd
inversions are necessary since
$(2/3)^5(2^{27}/3^{15})(x-900)>x$, using $2^{32}>3^{20}$
and $x>64^{15}$. This proves $q\ge21$.

With $f$ as in the earlier residue calculation, each retained cut
has total successful suffix measure at most $f_{v\bmod27}/R_r^2$.
Indeed its actual value varies in steps of $27\cdot2^{A+n+r}$
times a further power of two for any extra binary continuation.
This is the exact hypothesis of the weight calculation. The same
geometric bound applies from $r=41$ on. The recomputed upper sums
round up to 8778 and 23059 millionths. Apply
[Theorem 2](../survivor-constraints-2026-12-12/LATE.md) at the fixed
extended source word, using the further binary restrictions only
to specify its progression. This proves the density assertions.

For the moving version put $H=2^l$. We have $A+n\le0.003l+7$ and
$z_*<(3/2)^n((81/64)^h x+1)\le4H^{1+1/2000}$ for large $l$.
There are $\gg H^{0.997}$ starts on the progression in the block.
The late endpoint lemma costs $O(lH^{0.995})$ starts uniformly.
For incoming lengths $d<\lfloor l/4\rfloor$ a slope above one
would require $x<2^{A+n}6^d<H$. The remaining congruences are
nested or disjoint and cost at most $2^{\lfloor l/4\rfloor}$ in
rounding after retaining maximal classes. This is the same transfer
as in the earlier density proof. Taking $n=\lfloor l/2000\rfloor-15$
and $h=15$ proves the last assertion. $\square$

**Interpretation.** For a proposed finite deadline depending on $h$,
fix $h$ and choose $n$ to exceed that deadline. The progression is
nonempty by parity coding and CRT. Most starts in it have no
smaller-$S$ meeting through the deadline. This does not produce one
positive start that evades every deadline. The required source may
change with $n$.
