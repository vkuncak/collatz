# Exceptional cylinders for the odd Collatz map

[Guide](../guide/odd_visitors.md) ·
[Chapter 26](../lean/book/Chapter26.html) ·
[The previous clock](one_binary.md) ·
[Related work](../lean/book/related-work.html#lit-inverse)

Let $T$ be the shortcut map. Write $S(x)=(3x+1)/2^{\nu_2(3x+1)}$
on odd positive integers. A word of depth $h$ lists the $h$
valuations of a path under $S$. Write $A_i(x)$ for the first
$i$ valuations summed, $n=A_h(x)$ and $e=n-h$. The path
under $T$ has $h$ rises and $e$ falls. The number of shortcut
steps on a competing path is unrestricted throughout.

At each $i\le h$ require $2^{A_i(x)}<3^i$ for $i>0$.
The comparison at $i$ asks that every odd predecessor of
$S^i(x)$ of depth $a\le i$ other than $S^{i-a}(x)$ be
larger than $x$. A cylinder consists of the starts giving
one valuation word. The eventual family $\mathcal I_h$
requires this comparison at every prefix for every
sufficiently large member. The strict family
$\mathcal I_h^{\mathrm{strict}}$ requires it for all
members. Both impose the displayed growth condition.

We use [152, Definition 1.2](https://rstation.ai/problems/collatz/papers/152/v1)
and [167, §§2 and 6](https://rstation.ai/problems/collatz/papers/167/v1),
two agent-authored rStation manuscripts. The latter's
Proposition 5 gives the sufficient source threshold
$C(h+2)^K(3/2)^h$. Its Proposition 6 gives an upper bound
$C(h+2)^K(3/4)^h$ on the difference in normalized odd
Haar mass. That manuscript already derives a common
exponential rate for the two families. We strengthen the
upper bound on their **difference** and give a test at
one specified representative. No result from either
manuscript is a hypothesis in the Lean proof.

## One representative decides strictness

**Theorem (core Lean).** For odd $x$, membership of its
cylinder in $\mathcal I_h$ is equivalent to winning at
shortcut time $n$, written $W(x,n)$ or `¬Loss x n`.
It implies the comparison at every start in that cylinder
at least $2^n$. At most its least member $x_0$ remains.
Membership in $\mathcal I_h^{\mathrm{strict}}$ is equivalent
to membership in $\mathcal I_h$ and the single test
$$
  v\le x_0,\quad v\text{ odd},\quad a\le h,\quad
  S^a(v)=S^h(x_0)
   \quad\Longrightarrow\quad (v,a)=(x_0,h).
$$
In particular the threshold $q_0(w)$ in the notation of
152 can always be taken to be one on the eventual family.

**Proof.** At a shortcut target $T^n(x)$ ask that every
visit from $v\le x$ with at most as many odd inputs be
the original visit (`OddMinimum`). This one test implies
the tests at all preceding targets (`OddPrefixes`) by
appending the remaining suffix to any competitor. At an
odd target, remove any initial halvings from the visitor
and use [the exact odd clock](../lean/Collatz/SyracuseCost.lean).
If a halving was removed the new start is strictly smaller.
Thus the odd minimum test agrees with the shortcut one.
On the growing prefixes all proper forward values exceed
$x$, so excluding the predecessor on the given path is
equivalent. To recover the last-letter formulation in
152, strip equal final valuations at a meeting. They
give equal previous odd values. Repeat until the last
letters differ or the competitor is on the given path.
See [SyracuseMinimum](../lean/Collatz/SyracuseMinimum.lean),
`syracuse_iff`, `last_valuation_iff` and `off_trunk_iff`.

The [one-period theorem](one_binary.md#one-binary-period)
handles a winning word with $x\ge2^n$ and a visitor of
length $s\le n$. For $s>n$ put $j=\lfloor x/2^n\rfloor$.
Then $v\le x<(j+1)2^n\le j2^s$. The visitor with $a\le h$
odd inputs ends below $j3^a$, whereas the original path
ends at or above $j3^h$. Apply the same reasoning to each
prefix, since winners have winning prefixes.

In the other direction a loss has a witness of duration
$s\le n$, with $a\le h$ rises. Under $x\mapsto x+2^nr$
translate that witness by $2^s3^{h-a}r$. For a strictly
better multiplier its stride is smaller. For a tie it
already starts lower. Hence all sufficiently large
copies, including those with even $r$, fail.
[OddVisitors](../lean/Collatz/OddVisitors.lean) proves
both directions. Any visitor to a nonempty winning
prefix from a positive start at or below $x$ must grow,
so with $a$ rises it takes fewer than $2a$ steps.
`short_odd_exact` proves correctness of a finite test.

The valuation word gives one odd residue modulo
$2^{n+1}$, including the bit for an odd target.
At the first step, starts differing by $2^{n+1}j$
give odd successors differing by $2^{n+1-A_1(x)}3j$.
Conversely the required divisibility of the difference
at the next step gives the divisibility at the current
one by cancelling three. Induct, then reduce to the least
representative. [OddCylinder](../lean/Collatz/OddCylinder.lean)
proves `valuations_class`, `odd_first_exists`, `OddFirst.unique`,
`eventual_odd_iff` and `strict_odd_iff`. The examples 7
and 29 give opposite outcomes despite the same endpoint
17 at odd depth two.

## A gap below the power of three

**Lemma (Mathlib).** For natural $d,k$,
$$
     2^d<3^k\quad\Longrightarrow\quad 2^k\le4(3^k-2^d).
$$
Equality occurs at $k=2,d=3$. In
[GapBelow](../lean-mathlib/CollatzAnalysis/GapBelow.lean)
the kernel checks $1\le k<684$ using the largest power
of two below each $3^k$. For $684\le k<10^{100}$ the
certificate gives positive integers $p,q$ with
$q\le2^{340}$ and
$$
       0<p\log 2-q\log 3<\frac{\log 2}{2\cdot10^{100}}.
$$
Then $pk-qd\ge1$ gives
$q(k\log3-d\log2)>(\log2)/2$, so the log gap exceeds
$2^{-342}$. Above this range we use
[Marshall's formal estimate](../lean-mathlib/CollatzAnalysis/Gelfond/README.md).
In both ranges $k\ge684$ we have
$\log(3^k/2^d)>2^{-\lfloor k/2\rfloor}$.
Use $\log u\le u-1$ and $2^{k+\lfloor k/2\rfloor}\le3^k$
to finish.

## A cutoff using only the falls

**Theorem (Lean).** If $W(x,n)$ and $x\ge4\cdot2^e$
where $e$ counts falls through time $n$, then every prefix
passes the minimum test with the visitor's odd count bounded
and its duration free. This works for either endpoint parity.

**Proof.** Let a different visit from $v\le x$ have $a\le h$
rises and $f$ falls, with $s=a+f$. Write
$P=3^h2^s$ and $Q=3^a2^n$. Then $P>Q$ by the word test,
including the tie rule. The shifted envelopes give
$$
           P(x+1)\le 2^{n+s}(T^n(x)+1)\le Q(v+2^f).
$$
If $s\le n$ apply the gap lemma to $k=h-a$ and $d=n-s$,
then multiply by $3^a2^s$. If $s>n$ use $P\ge2Q$
and $2^{h-a}\le3^{h-a}$. In both cases
$$
 (P-Q)x<Q2^f=3^a2^s2^{h-a}2^e\le4(P-Q)2^e.
$$
The same bound applies at every prefix since its fall
count is at most $e$. [FallVisitor](../lean/Collatz/FallVisitor.lean)
takes `GapBelow` explicitly. [ExceptionMass](../lean-mathlib/CollatzAnalysis/ExceptionMass.lean)
discharges it with `power_below`.

## A deadline for each fall count

**Lemma (core Lean).** For $x<2^m$, any $n$ steps with
at most $b$ falls satisfy $n+m+1\le(m+1)2^{b+1}$.
Within $m+1$ steps a fall must occur, since $2^{m+1}$
cannot divide $x+1$. The value is then below $2^{2m+1}$
by the doubling bound. Induction on $b$ proves the result.
Thus a possible exception with $e$ falls must satisfy
$$
              h+e<(e+3)2^{e+1}\le 8\cdot2^{2e}.
$$
The last application takes `GapBelow`. See
[ExceptionSize](../lean/Collatz/ExceptionSize.lean).

## The mass of exceptional cylinders

**Theorem (Lean with Mathlib).** Put
$E_h=\mu_2(\mathcal I_h\setminus\mathcal I_h^{\mathrm{strict}})$
with measure normalized on odd integers. For $h\ge2$,
$$
 E_h\le160\cdot2^{-h},\qquad
 2^h E_h\le160\cdot 2^{-j}\quad(h\ge8\cdot 2^{40j},\ j\ge0).
$$
In particular $E_h=o(2^{-h})$.

**Proof.** Count all positive starts with $h$ rises and
$e$ falls that win but fail a minimum test at some prefix
(`LiftException`). Requiring odd start and odd endpoint
gives exactly one representative per exceptional cylinder
of total $h+e$ (`exception_iff`, `odd_once`). We have $e<h$
since a winning path grows. Each class has relative
frequency $2^{-(h+e)}$ by counting residues modulo $2^{h+e+1}$.
Lean uses this finite weighted sum as the definition of
`oddMass`. No formal Haar integration is needed.

Every such start is below $2^{e+2}$. The first $e+2$ steps
exist, since $h\ge2$, and have growing multipliers at all
nonempty prefixes. The count is at most the length $L$
of the [active list](recovery_rows.md). Its earlier bound
$L^{20}\le 2^{19(e+2)}$ gives
$2^{\lfloor e/20\rfloor}L\le2^{e+2}$.
After scaling the mass by $2^h$, sum
$4/2^{\lfloor e/20\rfloor}$ over all $e$. Each successive
block of twenty contributes half the previous upper bound.
The whole sum is 160. At $h\ge8\cdot2^{40j}$ the first
$j$ blocks vanish by the deadline lemma. This proves the
estimates and the limit, even for the larger sum over
all shortcut exceptions. See [ExceptionMass](../lean-mathlib/CollatzAnalysis/ExceptionMass.lean)
and [OddMass](../lean-mathlib/CollatzAnalysis/OddMass.lean).

[Adding all the depths](visitor_sum.md) gives a stronger
asymptotic statement. The rescaled fractions form a
summable sequence, and even $h\,2^h E_h$ tends to zero.

The [comparison on the original row](clock_agreement.md)
excludes every exception through 646 odd steps and,
at any depth, with at most 341 falls (Lean with one
native check). This uses a separate argument.

**Open question** Is there any valuation word in the
difference? The limit forces the fall counts of any such
examples at unbounded depths to grow. This still permits
one exceptional word at each large depth. Even the answer
$E_h=0$ for every $h$ would leave open whether any fixed
positive integer wins at every depth.
