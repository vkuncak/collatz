# A short route from any unit to a merging member of the section

Use $T(n)=n/2$ for even $n$ and $(3n+1)/2$ for odd $n$. Write
$S=20+27\mathbb N$ with index zero allowed. A merger of $u$ with
$y$ at clocks $(t,d)$ means $T^t u=T^d y$. Let $L$ be the next
positive-time visit to $S$ or 1.

**Theorem 1.** For every positive $u$ coprime to 3 there is a merger
with a positive $y\in S$ satisfying

$$
 y\le48u+26,\qquad t\le5,\qquad d\le11,\qquad o_d(y)\le4.
$$

Here $o_d$ is the odd count before step $d$. The constants 48 and
26 are optimal, in that order, even allowing **any finite collection**
of pairs of shortcut words. The lower bound concerns these finite
certificates. With no deadline on either clock a convergent $u$
can always merge with 20.

**Corollary for a least counterexample.** Suppose $x=27k+20$ is
the least nonconverging member of $S$, equivalently $k$ is the
least index whose landing orbit misses zero. Then

* For every positive unit $u$ sharing any future point with $x$,
  $48\,\operatorname{oddpart}(u)+26\ge x$.
* $v_2(x)\le4$. In the equality case $x=16u$, the odd part $u$
  must be $-1\bmod256$, with
  $u\bmod2187$ in
  $\{35,224,278,548,710,764,953,1007,1736,1763,2006\}$.

This strengthens the factor $2^{17}$ and valuation bound 17 in
[guide Theorem S5](../../../guide/parts/04_sufficient_set.md).
The merging source $y$ may be outside an eventual cycle or outside
the adaptive set. These inequalities use minimality over **all** of
$S$. They cannot be imposed by this argument on the minimum of a
cycle or on the least nonconverging adaptive index alone.

**Theorem 2.** The four-halving case cannot be eliminated by any
fixed source deadline, even allowing unrestricted incoming arms.
For every integer $H\ge1$, take the progression

$$
 x=16u,\qquad u\equiv224\bmod 3^{39},\qquad
 u\equiv-1\bmod2^H,\qquad u>0.
$$

Each $x$ belongs to $S$. Among these $x$, the relative natural
density admitting any merger $T^a x=T^d y$ with $y\in S$, $0<y<x$,
$a\le4+H$ and arbitrary $d$ is **less than 0.0334**. Pointwise,
every such merger needs $o_d(y)-o_a(x)\ge37$.

Run <code>python3 -B check.py</code> here with a C++17 compiler.
[check.py](check.py) and [cut.cpp](cut.cpp) are parts of these
ordinary proofs. The decimal bounds are checked as rational numbers.

## 1. The finite merger table

The inverse letters are $E(v)=2v$ and $O(v)=(2v-1)/3$. For a fixed
positive integer input, integrality of the final result ensures
integrality throughout, since a first failed odd inversion leaves
a power of three in the denominator that cannot cancel. Thus every
inverse step is positive and reverses an actual shortcut step.

For every unit residue modulo $27\cdot3^h$ keep an inverse word
taking all its members to $S$, represented by
$(av+b)/3^h$. At $h=0$ use the unique number of doublings between
0 and 17. At stage $h>0$ keep the old candidate and also try $i$
doublings followed by an odd inversion, $0\le i\le17$. Skip
nonintegral results and multiples of three. The resulting residue
modulo $27\cdot3^{h-1}$ is fixed. If its previous entry is $(c,d)$,
the new coefficients are $(2^{i+1}c,3d-c)$. Retain the least pair
in lexicographic order. This constructs witnesses and needs no
optimality assumption on the search.

At $h=4$ take all 1,458 unit residues modulo 2187 and the 32
possible first five forward parities of $u$. At each time $0\le t\le5$
the current residue is determined since 2 is invertible modulo
2187. Compose the corresponding inverse entry with that prefix and
again minimize slope, breaking ties by intercept. The checker verifies
both words at two consecutive representatives of each joint class
modulo $2187\cdot32$. Parity coding fixes the forward word on this
class. The inverse guards then hold throughout by the table construction.

For $D=81\cdot32$, write the resulting member of $S$ as
$(Au+B)/D$. The 46,656 comparisons give $A\le48D$ and
$A+B\le74D$. These imply the stated bound for all $u\ge1$.
Equality of slopes occurs only for $u\equiv1504\bmod2187$ and
first four parities odd. There the clocks are $(2,6)$ and the
inverse word is $EEEEOE$, yielding exactly $48u+26$. All other
slopes are at most $128/3$.

If $u$ merges with a least $x$, its odd part also merges and all
the table witnesses are at least $x$. For $32\mid x$, apply the
table at $u=x/32$. Every cell with $32u\equiv20\bmod27$ gives
$y<32u$, checked at its least positive ternary representative
with slope below 32. This rules out all $v_2(x)\ge5$. For $x=16u$
with $u$ odd, the same comparison leaves only the eleven indicated
residues with the first four odd steps.

In this last case $u\equiv8\bmod27$ and $u\ge35$. Write
$u+1=2^r w$ with $w$ odd. The four halvings from $x$ reach $u$
without an earlier return. The first odd step enters 26 modulo 27,
then the remaining odd steps stay there. One even step and a final
step of parity $b$ return to $S$, giving
$4L(x)+1=3^{r+b}w$. Were $r\le7$, the inequality
$3(3/2)^7(36/35)<64$ would give $L(x)<16u=x$.
This proves $r\ge8$.

## 2. Lower bounds for finite certificates

Use either row of the following table, with $a$ an integer anchor
and $Gu+B$ the comparison value.

| $a$ | $G$ | $B$ |
|---:|---:|---:|
| 3691 | 48 | 26 |
| 224 | 16 | 0 |

Suppose $u\ge a$, $u\equiv a\bmod3^N$, $N\ge3$, and its first $t$
steps are odd. Write $q=o_d(y)$ for a merger of $u$ with $y\in S$
at clocks $(t,d)$. We claim

$$
 q-t\le N-3\quad\Longrightarrow\quad y\ge Gu+B. \tag{1}
$$

The common value is $(3/2)^t(u+1)-1$. Reverse the incoming word.
At any prefix with $j\le t$ odd inversions and $e$ even inversions
the value is
$$
 2^e(3/2)^{t-j}(u+1)-c .
$$
The integer $c$ starts at 1 and is updated by doubling or by
$c\mapsto(2c+1)/3$. Integrality follows by subtraction, since
$2^t\mid u+1$. Thus $1\le c\le2^e$. For fixed $e$ all possibilities
are found by starting with $\{1\}$, alternating one doubling of
the list and closure under the integral odd update. That closure
terminates because the update strictly decreases $c>1$.

**Fewer than $t$ odd inversions.** Put $r=t-q>0$,
$\rho=2^e(3/2)^r$. Then $y=\rho(u+1)-c\ge\rho u$.
If $e\ge6$ or $r\ge11$ the bound follows immediately. In the
remaining cases with $\rho>G$ one checks $(\rho-G)a>B$.
For $\rho\le G$ require $\rho(a+1)-c\equiv20\bmod27$ using the
inverse of 2. Only the first row has a solution,
$(e,r,c)=(5,1,22)$, giving $48u+26$.

**At least $t$ odd inversions.** Split immediately after inversion
number $t$ among the odd ones, using the empty split at $t=0$.
At the split the value on replacing $u$ by $a$ is the positive integer
$V=2^e(a+1)-c\ge2^e a$. The final value $Y$ under the same replacement
is in $S$, because
$$
 y-Y=\rho(u-a),\qquad \rho=2^{d-t}/3^{q-t},
$$
and the right side is divisible by 27. Inverting from $V$ verifies
positivity and gives an actual path from $Y$ to $V$. Moreover
$Y<\rho(a+1)$ since the split has a strictly negative offset and
each later inverse step has nonpositive offset.

For $Y\ge G(a+1)$ this implies $\rho>G$, and progression spacing
gives $Y\ge Ga+B$ in both rows. To check the remaining $Y$, follow
every member of $S$ below $G(a+1)$ to 1. Their respective highest
values are 296,639,576 and 638,468, so only finitely many $e$ with
$2^e a$ at most that high need checking. The first row never meets
a $V$. In the second row the only hits have $Y=16a$, $0\le e\le4$,
$c=2^e$, and the path from $Y$ consists of $4-e$ halvings.
Thus $\rho=16$ and $y=16u$. The subsequent cycle at 1 misses every
$V$. This proves (1).

For any finite menu of word pairs take $N$ at least three more
than the largest odd excess, and force enough initial odd steps
to cover all its forward clocks. CRT gives arbitrarily large such
$u$ in the first row. This proves optimality in Theorem 1.
In the second row a merger before the fourth halving can be extended
to that halving, preserving odd excess by appending common steps.
Equation (1) therefore gives the pointwise assertion of Theorem 2.

## 3. An unlimited incoming search

Pad any proposed merger from the progression of Theorem 2 to the
common forward time $4+H$. Apply
[the unrestricted density theorem](../../survivor-constraints-2026-12-12/LATE.md)
with this fixed word and progression. It suffices to bound ternary
cylinder mass for the successful inverse words of overall slope
$\le1$ relative to $x$. Equation (1) permits a cut at the
$(H+36)$th odd inversion. Its total length is $H+e$ for some
$e\ge36$. At the anchor $a=224$ its value $v$ is an odd positive
unit with
$$
 v < 225R_e,\qquad R_e=2^e/3^{36}.
$$
Indeed the split after $H$ odd inversions is as in Section 2,
and the argument for $Y$ works at the cut since $N=39$.
On the full progression the cut value is $v+R_e(u-224)$.
This has step 27 times a power of two, so paths with the same
$(v,e)$ need be counted only once.

For $36\le e\le75$ the following procedure includes all possible
cuts simultaneously. Enumerate odd units up to
$\lfloor225\cdot2^{75}/3^{36}\rfloor=56\,632\,668$. Follow each
forward to the 36th odd step, using $\ell\le75$ steps in total.
If such a step is absent, skip the candidate. Any doublings between
the split and the first subsequent odd inversion can be absorbed
into the split. Thus the new value must equal $225\cdot2^r-c$
for $r=e-\ell\ge0$ and $1\le c\le2^r$. The possible intervals
$[224\cdot2^r,225\cdot2^r)$ are disjoint.

Test $c$ backwards to 1 by halving when even and using $(3c-1)/2$
when odd. Exactly $r$ halvings are required. Reject if $c$ exceeds
2 to the power of the remaining halving count. This eliminates
only impossible centers, independently of $H$. The checker uses
unsigned 64-bit arithmetic. In the first loop the value plus one
is bounded by $56\,632\,669(3/2)^{36}<2^{63}$, and $r\le39$
in the center test.

Finally apply the [inverse weights](../../survivor-constraints-2026-12-12/DENSITY.md)
$f_i=W_i/W_{20}$ from the earlier merger analysis. The checker
verifies $4W_i=W_{2i}+3\sum_{3j+1=2i\bmod27}W_j$ with indices
modulo 27. A node at slope $\sigma$ relative to $x$, residue $i$,
and relative cylinder measure $p$ has weight $pf_i/\sigma^2$.
Doubling multiplies the slope by 2. An odd inversion multiplies it
by $2/3$ and splits into three equal cylinders when allowed.
These identities conserve total weight. Multiples of three have
zero weight and cannot return to $S$. Stopping at the first visit
to $S$ of slope at most one bounds the union of successes by the
initial weight, first for every finite tree and then in the limit.

Each cut costs at most $f_{v\bmod27}(16/R_e)^2$. The finite sum
is below $0.0033$. For larger $e$ there are at most
$225R_e/54+1$ odd candidates per residue. With $I=3^{36}/2^{75}$
the tail costs at most
$$
 16^2\left(\sum_i f_i\right)
 \left(225I/54+I^2/3\right)<0.0301.
$$
This proves Theorem 2. It allows every fixed $H$ with the same
upper bound. It does not bound mergers after the prescribed clock.

## 4. A density clarification

The same [unrestricted density theorem](../../survivor-constraints-2026-12-12/LATE.md)
applies at forward time zero on $S$ itself. The slope-one case is
the empty word and cannot decrease. Thus the infinite ternary
mass in [the earlier predecessor test](../../index-restrictions-2026-12-12/MINIMUM.md)
is also the relative natural density of targets with any smaller
direct $S$ ancestor, with no limit on jumps. In particular that
density lies strictly between 0.2611 and 0.2714. This transfer uses
the late-endpoint estimate, beyond the fixed-jump argument there.
It does not give an upper bound on general two-arm meetings.
