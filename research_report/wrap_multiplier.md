# Detecting a wrap from the parities of a 64-bit cycle

[Chapter 1A](../lean/book/Chapter01A.html) ·
[Guide](../guide/machine_words.md#what-the-parities-can-tell-us) ·
[Lean dependencies](../lean-mathlib/machine_verification.txt) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#29-a-test-for-every-period)

This note concerns [the unsigned 64-bit loop](machine_words.md).
On even inputs divide by two. On odd inputs reduce $3x+1$
modulo $2^{64}$ **before** division. Extend the step at
0 and 1 for convenience. Put $W=W_{64}$.

## Which cycles can correspond to exact ones?

Take a cycle of $W$ avoiding 0 and 1. Follow one least-period
lap. Let $t$ be its length, $h$ its number of odd inputs and
$r$ the number of these odd inputs at which the numerator
does **not** wrap. The slope of the exact affine map specified
by the parity word is $A=3^h/2^t$. Exactly one of the following
holds.

1. The machine never wraps. Its states form an exact shortcut
   cycle and $A<1$.
2. The machine wraps. Then $A>11/10$.

In particular a wrapping machine lap cannot occur as the
parity word of a positive integer cycle under the exact
shortcut. This is an **all-period** distinction, in contrast
to the stronger but short-range inequality
$A>3$ for nontrivial machine cycles of length at most 125,742.
The exact affine slope need not equal the ratio of final to
initial machine values. The latter is 1 on either cycle.

The [core reduction](../lean/Collatz/WrapSign.lean)
formalizes the alternatives. The [Mathlib proof](../lean-mathlib/CollatzAnalysis/WrapSeparation.lean)
gives `Machine.dichotomy` on a simple lap and
`Machine.separated` for any return time. For the latter
use a common multiple with the least period to transfer the
sign relative to 1. The theorem uses the exact 32-bit height
check (`DropScan.checked32`) for the lower edge of the band.
It does not need the 32-bit wraparound checks, the finite
64-bit period search or an external verification interval.

## A count on just the lower 32 bits

All states of this lap are in $2^{32}<x<2^{63}$.
The first 32 input parities agree with the parities of
the exact shortcut. More generally at width $w$, the
first $w$ parities agree because each step can lose at
most one correct low bit. Thus the next 32 parities are
determined by the low 32 bits even on a wrapping path.

Mark an odd input if at least 20 of those 32 parities
are odd, including the initial input. The number of
marked residues modulo $2^{32}$ is
$$
       B=\sum_{i=19}^{31}\binom{31}i=301\,766\,029.
$$
The [proof of the count](../lean-mathlib/CollatzAnalysis/WrapResidues.lean)
uses the two binary lifts with opposite new parities.
The computation is a small Pascal triangle.

On every unmarked odd input the number of genuine rises
in that 32-step segment is at most 19. With $D=3\cdot2^{32}$
the [earlier estimate](machine_words.md) gives
$$
 (D-32)2^{32} W^{32}(x) \le D 3^{19}x,
 \qquad W^{32}(x)\le \frac{11}{40}x .
$$
Both facts are in [WrapShare](../lean/Collatz/WrapShare.lean).

## A reciprocal budget for one lap

Let $S=\sum 1/x$ over the lap and $O$ the part on odd inputs.
For marked inputs write $x=2^{32}j+v$, $0\le v<2^{32}$.
At most $B$ such inputs occur for each $1\le j<2^{31}$,
since the states of a least-period lap are distinct.
The positive high parts satisfy
$$
 \sum_{1\le j<2^{31}}\frac1j
 \le 1+30\left(\frac12+\frac13\right)=26 .
$$
Indeed split each dyadic block $[2a,4a)$ at $3a$.
The marked contribution to $O$ is therefore at most
$26B/2^{32}<1.83$. This is a packing bound on all possible
states. No set of $2^{31}$ or $2^{32}$ records has to be built.
See [WrapHarmonic](../lean-mathlib/CollatzAnalysis/WrapHarmonic.lean)
and [WrapPacking](../lean-mathlib/CollatzAnalysis/WrapPacking.lean).

Now use two rotations of the **same** lap.

* Shift by one step. The reciprocal doubles on an even
  input and is at least $3/5$ of the previous reciprocal
  on an odd input. Thus $S\ge2(S-O)+3O/5$, or $S\le7O/5$.
* Shift by 32 steps. Each unmarked odd input contributes
  at most $11/40$ times the reciprocal at its shifted
  position. Thus $O\le 1.83+11S/40$.

Combining gives $O\le122/41<3$. The argument works even
when the lap is shorter than 32 steps. Rotation still
permutes the states. [WrapRotation](../lean-mathlib/CollatzAnalysis/WrapRotation.lean)
and [WrapWeights](../lean-mathlib/CollatzAnalysis/WrapWeights.lean)
prove the inequalities and $O<3$ in Lean.

## Paying for the additions

The product of $2W(x)/x$ around a lap is $2^t$.
An even step has ratio 1. On a wrap, $x<2^{63}$
gives $3x+1-2^{64}\le x-1$, hence the ratio is below 1.
On an actual rise the natural logarithm of the ratio is
$$
       \log 3+\log\left(1+\frac1{3x}\right)
       \le\log 3+\frac1{3x}.
$$
Summation now gives
$$
           t\log2< r\log3+1,\qquad 11\cdot2^t<30\cdot3^r
$$
using $e<30/11$. This is
[WrapLog](../lean-mathlib/CollatzAnalysis/WrapLog.lean).
If $h\ge r+1$ the exact slope exceeds $11/10$ as claimed.
In the clear case the exact equality $2^t x=3^h x+C$
gives $3^h\le2^t$. For $t>0$ equality is impossible by
parity.

## Relation to previous work

Compare [our earlier interval bound](sections/orbit_sparsity_proof.tex)
for one ordinary orbit, [the finite path sum](fall_clock.md)
and the discussion of Garcia and Tal and Said Duran in the
[book](../lean/book/related-work.html#lit-growth).
The parity bijection and using reciprocal sums to control
the additive correction are established techniques.
The two rotations give a small **absolute** bound on a
wrapped lap within the available band. We did not locate
this sign test for unsigned arithmetic in those sources.

[Nashida's abstraction graph](https://doi.org/10.5281/zenodo.23081448)
assigns weight $\log3-\log2$ to an odd shortcut input and
$-\log2$ to an even one. Our result identifies the sign
on each cycle of the lower half at width 64 directly from
the presence of overflow. In the expanding case the
corresponding periodic 2-adic point $C/(2^t-3^h)$ is
negative as a rational number.

**Open question.** Does any cycle requiring a wrap actually
exist at width 64? A proof of expansion for such cycles
does not imply their existence or rule it out.
