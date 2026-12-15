# From the error before one to every binary digit

[Chapter 55](../lean/book/Chapter55.html) ·
[Guide](../guide/global_residue.md) ·
[Core queries](../lean/residue_verification.txt) ·
[Mathlib queries](../lean-mathlib/whole_verification.txt) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#33-every-column)

## The correction before one

Use exact shortcut arithmetic. Put $x_i=T^i x$ for $x>0$,
count $h$ odd inputs among $x_0,\ldots,x_{t-1}$ and put
$$
       R_t=\frac{2^t x_t}{3^h x},\qquad
       C_t=\sum_{i<t,\ x_i\text{ odd}}\frac1{x_i}.
$$
If the inputs are **distinct and greater than 1**, then
$$
          C_t<3,\qquad 1\le R_t<e<30/11 .
$$
The endpoint can repeat an input or equal 1. The assertion
has no upper bound on $t$, $x$ or the maximum. In particular
if $t$ is the first visit to 1 it gives an explicit bound for
[Roosendaal's residue](../lean/book/related-work.html#lit-growth),
since a repeat before this visit would trap the trajectory.
The exact factors after dividing out $3^h/2^t$ are 1 on
even steps and $1+1/(3x_i)$ on odd steps, giving
$0\le\log R_t\le C_t/3$.
[WholeCost](../lean-mathlib/CollatzAnalysis/WholeCost.lean)
proves the result by cutting the path at the first input
at most $2^{32}$. The initial part costs below two and
the remaining part at most one.

## From a first drop to a total cost

Use natural-number arithmetic throughout the two finite
checks. For $1\le x\le2^{20}$, [ResidueScan](../lean/ResidueScan.lean)
charges $1+\lfloor(2^{20}-1)/y\rfloor$ at each odd input $y$
before the first 1. It charges zero on even steps. This is
upward rounding of $2^{20}/y$ at positive $y$. The total
is at most 723388 and the first 1 occurs by time 329.
Consequently $C_t\le723388/2^{20}<0.69$ throughout this part.
[ResidueNative](../lean/Collatz/ResidueNative.lean) uses a
single compiled assertion. The start 993 uses every unit
by [kernel reduction](../lean/Collatz/ResidueBase.lean).
This concerns the rounded sum on a finite interval.

For $2^{20}\le x\le2^{32}$ the [first drop](drop_scan.md)
is by time $j\le447$. Its multiplier is below one and hence
at most $400/401$ by the [power gap](drop_scores.md).
Every even output through the drop is at least $2^{19}$,
including the last. By the shifted allowance on falls,
$$
 \frac{x_j+1}{x+1}\le
 \frac{2(2^{19}+1)}{2(2^{19}+1)-447}\frac{400}{401}
 \le \frac{499}{500}.
$$
[ResidueDrop](../lean/Collatz/ResidueDrop.lean) concludes
$500x_j\le499x$. Here the first-drop deadline uses the
existing compiled check through $2^{32}$.

We prove $C_t+223500/x\le1$ in this middle range.
Every prefix through the first drop costs at most $447/x$.
If there is no remaining part, or if it starts in the
small range, the bound follows from $0.69+223947/2^{20}<1$.
Otherwise $223947/x\le223500/x_j$ allows induction on
the remaining time. The estimate applies even if the path
temporarily rises far above $2^{32}$. See
[SmallCost](../lean-mathlib/CollatzAnalysis/SmallCost.lean)
and [MiddleCost](../lean-mathlib/CollatzAnalysis/MiddleCost.lean).

## A smaller sum above the threshold

Use the [binary score](score_paths.md) on the high part.
At an odd input $z$, $2Tz=3z+1$ is a unit modulo 3. Even
steps preserve this property. Every flagged input is odd,
so at most one flag can be a multiple of three.

For $y=j2^m+r$, $16\le j<32$ and $0\le r<2^m$, the low
part controls whether $y$ is flagged. For fixed $r$ a
single residue class of $j$ modulo three gives multiples
of three. Whichever class is excluded, the sum of the
remaining $1/j$ is at most $1/2$. Thus for any segment
of distinct inputs at least $2^{32}$ the total weight of
flags is at most
$$
            \tfrac12 A_{28}+2^{-32}.
$$
The last term restores the possible exception. Use
$A_{28}<0.553$ and the payment bound with endpoint at
least $2^{31}$ for a nonempty segment. Its odd reciprocal
sum is at most
$$
 7.01(0.553/2+2^{-32})+18/2^{31}+1/400<2.
$$
This part is independent of compiled checks.
[UnitBand](../lean-mathlib/CollatzAnalysis/UnitBand.lean)
and [UnitPack](../lean-mathlib/CollatzAnalysis/UnitPack.lean)
are counts on finite sets. [UnitArc](../lean-mathlib/CollatzAnalysis/UnitArc.lean)
and [UnitCost](../lean-mathlib/CollatzAnalysis/UnitCost.lean)
apply them to actual trajectories.

## Every word width

Now consider the separate [unsigned recurrence](machine_words.md).
On a segment starting in the lower half of width $w=b+1$
and **ending on a wrap**, let $q$ count wraps and $h$ odd
inputs. Its endpoint is strictly below
$(10/11)^q(3^h/2^t)x$. In particular any lap with $q>0$
satisfies $3^h/2^t>(11/10)^q$.
This is the [per-wrap result](overflow_count.md) without
the lower bound on width. Just before the first exact
crossing of $2^b$, distinctness and avoidance of 1 are
automatic for all inputs through the penultimate step.
The correction on these steps is below $30/11$, and the
last step costs a factor greater than three. Neither
this argument nor the exact applications use a computed
list of machine cycles.

## Exact trajectories have no missing columns

Return to **exact** $T$. For any $b\ge0$ the inequality
$2^b\le x<2^{b+1+k}$ forces a 1 in binary column $b$
by time $k+2^{b+1}$. A tail from any date on attains at
least $2^b$ iff that column shows a 1 somewhere on the
tail. Indeed a contracting machine lap cannot wrap, so
the hypothesis of the [bit theorem](bit_readings.md)
holds for every column.

Let $H=\max_{0\le i\le n}x_i$. Then
$$
   \bigvee_{i=0}^n x_i=2^{1+\lfloor\log_2 H\rfloor}-1
     \qquad(n\ge x>0).
$$
Here the operation on the left is bitwise OR. For any
bit below or at the leading bit of $x$, the deadline
implies a visit by time $x$ as in the
[high-bit proof](overflow_count.md). For all higher
positions reached, a first crossing sets the bit.
On an exact cycle of period $p>0$, take $n=p-1$
regardless of $x$. Every future value already appears
in that one lap, so the tail test covers every bit
through the maximum. See
[ResidueConsequences](../lean/Collatz/ResidueConsequences.lean)
and [AllWidths](../lean-mathlib/CollatzAnalysis/AllWidths.lean).

## Scope and literature

[Nadir, §6 and Corollary 7.1](https://doi.org/10.5281/zenodo.24989605)
supplies the inverse potential method and a weak residue
bound via finitely many small cases. His high estimates
are numerically stronger where they apply. Our earlier
[conditional four-thirds bound](../research_directions/fall-clock-2026-12-14/RESIDUE.md)
uses an external delay record. Here the two finite inputs
are `DropScan.checked32` and `ResidueBound.checked20`, both
`native_decide`. The proof gives a weaker numerical bound
with the finite computations included and covers
nonterminating simple prefixes. It proves neither maximality
of the residue at 993 nor convergence.

The application uses [Nashida's lifting viewpoint](https://doi.org/10.5281/zenodo.23081448)
and the [graph criterion of Monks et al.](https://arxiv.org/abs/1204.3904).
The new step in this argument is to verify the sign
condition for every lower-half graph at once. A wrapping
cycle is still possible, as at nine bits. At 64 bits the
question whether the unsigned loop exits on every input
remains unresolved here.
