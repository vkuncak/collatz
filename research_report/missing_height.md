# Height and the time to a first drop with one bit clear

[Chapter 58](../lean/book/Chapter58.html) ·
[Guide](../guide/missing_height.md) ·
[Core queries](../lean/quiet_verification.txt) ·
[Mathlib queries](../lean-mathlib/quiet_height_verification.txt) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#37-height-and-first-drops)

Fix $b>0$, $L=2^b$ and $w=b+1$. A run with bit $b$
clear consists of **exact** shortcut values $x,T x,\ldots,T^t x$
for $x>0$ with that bit zero at every date, **including**
the endpoint. Its gain is $T^t x/x$. For comparison the
unsigned loop uses $W_w(r)=T(r)\bmod L$. A wrap on a
cycle means $T(r)\ge L$ on that step. Every entry of
a cycle lies below $L$.

## Three forms of unbounded growth

The following are equivalent.

1. Some cycle of $W_w$ has an overflow.
2. On some run with bit $b$ clear the endpoint exceeds
   the start and is congruent to it modulo $2^{b+1}$.
3. The gains of runs with bit $b$ clear are unbounded
   over all positive starts and all finite times.

Proof of 1 to 2. Read one lap of length $p$, with $h$ odd
inputs. The [per-overflow estimate](global_residue.md)
gives $3^h>2^p$. The [finite lifting theorem](bit_readings.md)
produces a positive exact start with the indicated readings.
As $2^pT^p x\ge 3^h x$, its gain exceeds one. See
[QuietCriterion](../lean/Collatz/QuietCriterion.lean).

For 2 to 1, the repeated residue yields a lap. If it
never overflows it is also an exact lap. The comparison
below then forbids a gain. The same comparison proves
3 to 1, and an expanding lap gives 1 to 3 quantitatively.

## A peak before the first repeated residue

Suppose no cycle overflows. Compare an exact value $u$
to its residue $r=u\bmod 2^{b+1}$ at the start of a
projected lap of length $p$. As long as we see the low
digits follow the lap, the parities on the two exact paths
agree. For $a=0$ or $1$,
$$
        (r+a)(T^i u+a)\le (u+a)(T^i r+a).
$$
At equal parity the shifted quantities have a common
nonnegative additive correction after multiplication by
the slope. Twice this correction is $a$ on an even step
and $1-a$ on an odd one. For $a=1$, the return of $r$
gives $T^p u\le u$, even when $r=0$.

After the first repeat, each subsequent position can
be compared to the position one period earlier by
rotating the lap. Thus every endpoint can be matched
or exceeded **on the same path** at a time before the
first repeated residue, in particular at some $i<L$.
This bounds the gain by $2^L$ since $T(u)\le 2u$.

At time $i$ take the least positive representative $s$
of $x\bmod 2^{b+1+i}$. Its low $b+1$ bits through time
$i$ agree with those from $x$. The $a=0$ comparison
with $s$ in place of $r$ gives $T^i x/x\le T^i s/s$.
Consequently there is a **maximum**, attained for some
$$
             i<2^b,\qquad 1\le s\le 2^{b+1+i}.
$$
This finite reduction in [QuietBound](../lean/Collatz/QuietBound.lean)
and [QuietPeak](../lean/Collatz/QuietPeak.lean)
needs no compiled tests. It applies even if an exact
nontrivial cycle occurs below $L$.

## Exponential growth at every prefix

Suppose instead there is a lap as in 1 with $q>0$
overflows. Then, for **each** $n$, an entire class
modulo $2^{b+1+n}$ has bit $b$ clear through time $n$
and satisfies simultaneously
$$
         \frac{T^i x}{x}>(11/10)^{qi/p},\qquad 1\le i\le n .
$$
Write $h_j$ for the odd count in the first $j$ inputs
on a periodic reading. Rotate to a maximum of $jh-ph_j$.
The new counts have $ph_i\ge ih$ at every time.
The exact lift therefore has
$(T^i x/x)^p\ge (3^h/2^p)^i>(11/10)^{qi}$.
See [QuietRise](../lean/Collatz/QuietRise.lean) and
[QuietPower](../lean/Collatz/QuietPower.lean).

In particular for any $K>0$ there is
$0<x<2^{b+1+8Kp}$ with gain greater than $2^{qK}$
at time $8Kp$. This uses $11^8>2\cdot10^8$.
The progression can change with the desired length.
There is no claim about unbounded growth of one
positive integer. The result describes a restricted
version of the height question with a fixed digit excluded.
The factor relative to $x$ and the absolute maximum
$M(k,t)$ at a fixed starting size need not have the same optimizers.

## A nine-bit example

The cycle from [Bannis's question](https://math.stackexchange.com/q/3203317)
returns to 47 after 14 shortcut steps. In exact arithmetic
$$
     T^{14}(6291503)=22674991,\qquad
     6291503\equiv22674991\equiv47\pmod{512}.
$$
The low nine bits along this exact path are
$$
  47,71,107,161,242,121,182,91,137,206,103,155,233,94,47 .
$$
Each is below 256. [QuietTest](../lean/Collatz/QuietTest.lean)
checks the clear digit, endpoints and machine lap in
the kernel. Hence the gains on runs missing bit 8 have
no finite upper bound.

## What exact convergence below the threshold buys

All unsigned words stop at width $w$ iff **both** of the
following hold.

* Gains on exact runs missing bit $b$ are bounded.
* There is no nontrivial exact cycle entirely below $L$.

Indeed a nonterminating trajectory eventually repeats.
Either its cycle overflows, or it follows an exact cycle
above 1. Conversely an overflowing lap cannot contain
an exit, and a nontrivial exact cycle below $L$ survives
unchanged. The two obstructions do not need to be
mutually exclusive. [QuietStops](../lean/Collatz/QuietStops.lean)
chooses the minimum in the second case.

[Bařina (2025)](https://doi.org/10.1007/s11227-025-07337-0)
reports exact verification below $2^{71}$. Accepting even
the part below $2^{63}$ eliminates the second obstruction
for 64 bits. Thus the unsigned question reduces to the
boundedness of the exact gains with bit 63 clear. The
[Mathlib corollary](../lean-mathlib/CollatzAnalysis/QuietHeight.lean)
takes the interval as an explicit premise. Neither the gain
equivalence nor the next criterion uses that premise.

## A first drop or a set bit

At every width $b+1\ge2$ the following are equivalent.

1. All unsigned words stop.
2. Some uniform $n$ guarantees that **every** exact
   $x>1$ shows bit $b$ or drops strictly below $x$
   by step $n$.
3. Statement 2 holds with $n=7(2^b+1)+1$ even when
   the test is restricted to $2\le x\le 2^{b+1+n}+1$.

For 1 to 2 the [odd-count inequality](machine_criterion.md)
gives $2h\le t+2^b+1$ on runs missing the digit.
Until a strict drop all inputs are at least two.
Thus an odd input is at least three and $2T(u)\le(10/3)u$.
If the endpoint has still not dropped, then
$2^t\le(10/3)^h$, so $4t\le7h$.
Hence $t\le7(2^b+1)$. Conversely a wrapping lap supplies
growing classes at **every** length. A small exact cycle
supplies one minimum that never drops. Either case
violates 2. Finally if the least representative above
one drops at step $i\le n$, the ratio comparison at
$a=0$ forces all larger members of the same class to drop
by then. An observed digit also transfers. See
[QuietDrop](../lean/Collatz/QuietDrop.lean) and
[QuietTest](../lean/Collatz/QuietTest.lean).

The stated limit on the starting range is a finiteness
result. Enumerating it would be much worse than testing
the unsigned state space directly. A practical application
would have to cover whole families at once.

**Open question.** Does this uniform deadline exist for
bit 63? The Lean proof of the equivalence at this bit
uses just the earlier compiled exact height check through
$2^{32}$. It gives no 64-bit classification.

## Relation to the literature

[Nashida, Lemma 2.4](https://doi.org/10.5281/zenodo.23081448)
already identifies the exact class of lifts of any finite
path and the rational 2-adic point of a periodic path.
His Theorem 4.1 analyzes termination for an exact map
with selected halting residue classes. In our case one
can declare a set bit halting. The remaining graph has
only one successor per vertex, so its expanding components
are isolated cycles. Following an expanding component for
arbitrarily many steps by varying the positive start is
already implicit in this framework. Permanent avoidance
by one positive start is another question. For instance
1 and 2 forever miss bit 63, despite both unsigned starts
terminating.

The extra input particular to the unsigned loop is
the sign of **every** overflowing lap. This identifies
overflow with the exact gain test. The sharp distinction
between a transient rise and a return to the same residue,
the quantitative factor per overflow at every prefix
and the uniform first-drop criterion use this identification.
See also [Monks et al., §6](https://arxiv.org/abs/1204.3904)
on visits to sets of residues in exact arithmetic.
