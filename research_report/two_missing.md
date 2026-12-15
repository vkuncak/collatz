# Two fixed zero bits and unbounded growth

[Chapter 60](../lean/book/Chapter60.html) ·
[Guide](../guide/two_missing.md) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#39-two-missing-bits) ·
[Lean dependencies](../lean/gap_verification.txt)

## A threshold at twelve

Let $T$ be the exact shortcut, $b\ge0$, $j>0$. Consider
all positive starts $x$ and all times $t$ with bits $b$ and
$b+j$ **both zero** in $x,T(x),\ldots,T^t(x)$. The bit of
weight $2^b$ is numbered $b$.

**Theorem.** The least separation $j$ for which **some fixed
pair** permits unbounded ratios $T^t(x)/x$ is **12**.

* For $1\le j\le11$ put $D=b+6$ at $j=6$ and $D=33$
  otherwise. Then $T^t(x)+1\le2^{b+D}(x+1)$ for every $t$.
* For $b=25$ and $j=12$, for every $k$ there is a positive
  $x$ with the two bits zero through time $7k$ and
  $T^{7k}(x)\ge4^kx$.

[GapGain](../lean/Collatz/GapGain.lean) proves this in Lean.
The upper bound uses the compiled check described below. The
examples have kernel proofs. They allow $x$ to vary with $k$.
In particular the result gives no divergent positive trajectory.

For the proof of the upper bound, the next section shows
that after $D$ steps the low $b+j+1$ bits stay below $2^b$.
From then on the remainder is a true exact trajectory, since
a step cannot double beyond $2^{b+1}\le2^{b+j}$ from below
$2^b$. It has the same parities as the full trajectory. If
$0\le r\le y$ have the same parity, then
$$
 (T(y)+1)(r+1)\le(y+1)(T(r)+1).
$$
On an odd step there is equality. On an even step expand
both sides. Iteration with $r$ the smaller remainder bounds
the remaining shifted gain by $2^b$ even for $r=0$. Allow
a factor of two on each of the first $D$ steps. This also
covers $t<D$.

For the lower bound use the unsigned map
$W_w(y)=T(y)\bmod 2^{w-1}$. At width 38 its lap is

```text
49395697087  74093545631  111140318447  29271524199
43907286299  65860929449   98791394174  49395697087
```

All values have bits 25 and 37 clear and stay above $2^{25}$.
The initial value has bit 35 set.
[GapExample](../lean/Collatz/GapExample.lean) verifies the
lap. Lift $k$ laps by the [finite copying theorem](bit_readings.md).
The six odd inputs in each group of seven give a factor
at least $3^6/2^7>4$ on the **exact copy**. This proves
the second assertion. Rotating the lap to put its initial
value at a prescribed final time also gives, for each $n$,
a finite exact copy with bit 35 set at time $n$.

## From two zero bits to an interval

Set $L=2^b$, $K=2^{b+j}$. While the upper bit stays
zero, the remainders modulo $2K$ follow $W_{b+j+1}$ and
belong to $[0,K)$. The lower bit is still zero in each.
Once a remainder is below $L$ it cannot cross back above
it. A first upward crossing would set bit $b$ since a
step from below $L$ stays below $2L$. If a final remainder
is at least $L$, all have been at least $2L$.

**Theorem.** For $1\le j\le11$, the following number of
steps ensures that the final remainder is below $L$. In
particular all positions from $b$ to $b+j$ in the last
value are zero. Count the initial value as time zero.

| $j$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Steps | 0 | 1 | 4 | 6 | 10 | $b+6$ | 20 | 15 | 22 | 20 | 33 |

For $b\ge3$ retain the quotient $u$ of a machine value
by $2^{b-3}$. Use the [three possible successors](top_bits.md)
with a remainder on the odd steps. Writing $P=2^{j+3}$, put
$$
 A_0=\{u:16\le u<P,\ \lfloor u/8\rfloor\bmod2=0\}.
$$
Keep $u\in A_0$ in $A_{m+1}$ if at least one of
$\lfloor u/2\rfloor,\lfloor3u/2\rfloor\bmod P,
(\lfloor3u/2\rfloor+1)\bmod P$ lies in $A_m$.
An actual $m$-step path ending high gives a start in $A_m$
([GapWindow](../lean/Collatz/GapWindow.lean)). We need at
most two layers of 16,384 Boolean entries.

For $j\ne6$ the indicated layer is empty. At gap six
$A_5$ has 20 members but **none** has its halved row in
$A_5$. Thus six future steps in the band force an odd
input. With $b+6$ steps the first $b+1$ inputs would
all be odd. For any map agreeing with $T$ modulo $2^b$
this implies $2^{b+1}\mid y_0+1$, contradicting the
absence of bit $b$ ([GapOdd](../lean/Collatz/GapOdd.lean)).

Test the cases $b<3$ directly on all 28,658 starts across
the eleven gaps. [GapTest](../lean/Collatz/GapTest.lean)
uses `native_decide` for the combined check, excluding
the intermediate counts. [GapSolid](../lean/Collatz/GapSolid.lean)
applies the result back to the unbounded exact problem.
The lap in the preceding section shows the conclusion
can fail for arbitrarily many steps at gap twelve.

## The exceptional gap of six

Say $n$ steps are possible at $b$ if both outside bits
$b,b+6$ stay clear on an exact trajectory but the final
value has some intervening bit set. Then

$$
 19\cdot3^n\le2^b\quad\Longrightarrow\quad
 \text{possible}\quad\Longrightarrow\quad
 3^n\le4\cdot3^7\cdot2^b .
$$

[GapSixBound](../lean/Collatz/GapSixBound.lean) proves both
integer inequalities. Thus the longest such duration is
$b\log_3 2+O(1)$ as $b$ tends to infinity.

**Necessary condition.** Put $K=64L$. For $b\ge3$ the
retained row with seven future steps in the band belongs
to one of the pairs $(214,215),(322,323),(484,485)$.
This is a small separate kernel check in
[GapPhase](../lean/Collatz/GapPhase.lean). Take $c=8,12,18$
respectively. Each pair gives
$$
            0<E=|19(y+1)-cK|\le4L .
$$
Zero is impossible by coprimality. The reference fractions
$8/19,12/19,18/19$ cycle under multiplication by $3/2$
modulo one. With eight future steps the input is odd,
and the row intervals force the same transition and the
same subtraction of $K$ on the actual shifted value.
Thus $2E'=3E$. With $n=m+7$ steps, $3^m$ divides the
positive final error at time $m$. This gives $3^m\le4L$
([GapTime](../lean/Collatz/GapTime.lean)). For $n\le7$
the claimed bound is immediate. For $b<3$ the deadline
already excludes $n\ge8$.

**Sufficient condition.** Choose
$$
        y_0+1=2^n\left(1+\left\lfloor
                    \frac{8K}{19\cdot2^n}\right\rfloor\right).
$$
Its one-sided error above the first center is at most
$19\cdot 2^n$. The successive inputs are odd for $n$
steps by the divisibility and $n\le b$. Each step carries
the error to $3/2$ of its old value, at most
$19\cdot3^n\le L$ throughout. Indeed throughout this error
range the three quotients $\lfloor y/L\rfloor$ are
$26,40,60$ respectively, so only the last phase wraps.
They all have bit zero clear and bit 3 set.
[GapSix](../lean/Collatz/GapSix.lean) verifies this induction.
After lifting, $b+3$ stays set and
$2^i(T^i(x)+1)=3^i(x+1)$ for **every** $i\le n$
([GapMiddle](../lean/Collatz/GapMiddle.lean)). This is the
largest possible shifted growth.

## Just before an overflow

**Unsigned result.** Let $x<2^{63}$. Suppose the input at
time $t\ge45$ makes the next 64-bit numerator overflow.
Then every bit from **52 to 62** appears at least once
in the 46 inputs from time $t-45$ through $t$. For each
position other than 57 only the last 34 are needed.

Indeed the input is at least $2^{62}$. If bit $b$ were
absent, the preceding argument applied to the machine
itself with $j=63-b$ would force the input below $2^b$.
For $b=57$ use $4\cdot3^7\cdot2^{57}<3^{45}$.
The same conclusion for a lap containing a wrap follows
by going around it as many times as needed. A full word
is in the lower half after one step. No estimate of the
period or external convergence result is used.
See [GapNearby](../lean/Collatz/GapNearby.lean).

## How the sources enter

[Monks et al., §6](https://arxiv.org/abs/1204.3904)
study vertex deletions in modular graphs. Here the first
deletion makes the graph deterministic. The second still
leaves paths confined to low values. We ask about the
**last value** and the **growth factor**, which lets us
ignore those paths after the first descent below $2^b$.
[Nashida, Lemma 2.4](https://doi.org/10.5281/zenodo.23081448)
explains why the width-38 lap gives exact paths of any
chosen length. The lifting principle is prior work.
The comparison with [digit automata](top_bits.md#relation-to-other-digit-methods)
also applies here. We have not seen the separation threshold
or the gap-six duration in these sources.
