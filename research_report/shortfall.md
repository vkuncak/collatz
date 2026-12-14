# A sharp comparison across fall counts

[Guide](../guide/shortfall.md) · [Chapter 16](../lean/book/Chapter16.html) ·
[Core Lean](../lean/Collatz/FourFalls.lean) ·
[Mathlib verification](../lean-mathlib/README.md#comparing-different-fall-counts)

## Same-clock differences

Let $t=h+d$. The number $U_d(h)$ counts distinct heights
after $t$ shortcut steps from all $(t+1)$-bit starts
with $d$ falls. Each increase of $h$ moves to a new
column and changes the starting band. Use the forward difference
$\Delta f(h)=f(h+1)-f(h)$ in **the number of rises**.
Set $H_d=(d+1)^2(d+2)$.

**Theorem.** Fix $1\le j\le m$. The identity
$$
 \Delta^{d-j}U_d(h)=\Delta^{m-j}U_m(h+d-m)
$$
holds for every $d\ge m$ and every $h\ge H_d$ if and
only if $4j\le3m$. Equivalently,
$\lceil4j/3\rceil$ is the least positive layer $m\ge j$
from which the comparison works for all larger layers.
Both tables of differences begin at the **same** time
$t=h+d$. They have different numbers of columns.

**Sharpness.** If $4j>3m$, even the comparison from
$m+1$ to $m$ cannot hold for all sufficiently large $h$,
no matter what cutoff is chosen.

[AdjacentCounts](../lean-mathlib/CollatzAnalysis/AdjacentCounts.lean)
proves the statements as `universal_clock` and `adjacent_clock`.
The degree result of [the preceding note](loop_spacing.md)
makes the threshold exact.

**Proof.** For $d\ge2$ let $B_d(h)$ count heights reached
both by a final rise and by a final fall. The [last-step
recurrence](last_step_counts.md) implies, at every $h\ge0$,
$$
 \Delta U_d(h)+B_d(h+1)=U_{d-1}(h+1).
$$
Apply $e$ more differences. From $h\ge H_d$ the middle
term is a difference of a polynomial of degree
$r=\lfloor(d-2)/4\rfloor$ with positive leading coefficient.
It vanishes when $e>r$. Its $r$-th difference is strictly
positive, so it cannot vanish eventually for any $e\le r$.
The identity after removing this term therefore holds
eventually exactly for $e>r$.

Now compare $m+1$ to $m$. Substitution gives
$$
 m-j>\left\lfloor\frac{m-1}4\right\rfloor
 \quad\Longleftrightarrow\quad 4j\le3m .
$$
This condition persists when $m$ increases with $j$
fixed. Iterating the adjacent equality proves the theorem
because the bound $H_d$ decreases with each reduction
of $d$ and the rise count increases. No uniform cutoff
in $d$ is assumed.

## The correction to the binomial bound

For $d\ge1$ define the nonnegative shortfall
$$
 D_d(h)=1+\binom{h+d-1}d-U_d(h).
$$
The [known equality cases](last_step_counts.md) give
$D_1=D_2=D_3=0$.

**Theorem.** For $d\ge4$,
$$
 \Delta^{d-3}D_d(h)=1\qquad(h\ge H_d).
$$
The shortfall at $h=H_d+n$ is a rational polynomial in
$n$ of degree exactly $d-3$ with leading coefficient
$1/(d-3)!$. In particular the first correction to
$1+\binom{h+d-1}d$ has order $h^{d-3}$, two degrees
lower than the first loss relative to all $\binom{h+d}d$
witnesses.

[Shortfall](../lean-mathlib/CollatzAnalysis/Shortfall.lean)
proves `shortfall_diff` and `shortfall_polynomial` in the
parameter $d=b+4$. Its `shortfall b h` is $D_{b+4}(h)$.
[CountLeading](../lean-mathlib/CollatzAnalysis/CountLeading.lean)
gives the reusable result `leading_from_diff` for an
arbitrary nonzero constant difference of a rational sequence.

**Proof.** Pascal's identity gives
$$
 \Delta D_d(h)=D_{d-1}(h+1)+B_d(h+1)-1.
$$
For $d\ge5$ the degree of $B_d$ is strictly less than
$d-4$, so another $d-4$ differences erase the last two
terms. This reduces the assertion to $d-1$. For $d=4$
we prove below that $B_4(h)=2$ for $h\ge3$.
Thus $\Delta D_4(h)=1$ for $h\ge2$. This completes
the induction. One further difference vanishes and
Gregory–Newton interpolation gives a polynomial.
The top difference of a degree-$k$ polynomial is $k!$
times its leading coefficient. The constant one forces
the exact degree and coefficient.

## Why the fourth layer has two shared heights

**Theorem.** For $h\ge3$ we have $B_4(h)=2$. For $h=1,2$
we have $B_4(h)=1$. Consequently $D_4(h)=\max(0,h-2)$
for every $h$.

Consider the two [reversed lists](fixed_falls.md#one-digit-per-rise)
with the rise-ending word first. The initial pair must be
$4,2$ or $4,0$. The second gives carry five with the
opposing digit forced to stay zero. Another comparison
would require $2^a+9$ divisible by three. This cannot
occur. Thus the first pair is $4,2$, with carry four.

With ceilings $4,2$ and carry four the next digits must
be among the following four possibilities.

| Digits | Next carry | Can take two more steps? |
|---|---:|---|
| $3,2$ | 4 | Yes, by repetition |
| $3,0$ | 5 | No further step |
| $1,2$ | 2 | Only $0,1$ can follow, then no step |
| $1,0$ | 3 | Only $0,0$ can follow, then no step |

The executable [test](../lean/Collatz/FourFalls.lean)
`staying 2` enumerates the first moves which admit another
two steps. Its only result is the state $(3,2,4)$, verified
with `decide +kernel`. The proof `pass_survives` shows that
this look ahead is necessary for **every** sufficiently
long accepted pair. At $(3,2,4)$ we may reuse the same
test with the larger first ceiling four. Iteration forces
the first $h-2$ digits of the second list to be twos.
The remaining two digits must be $22,20,21$ or $00$.
These represent just two heights, since $22$ agrees with
$20$ and $21$ agrees with $00$ by the carry test.

Both possibilities occur. The general bridge gives a
second list consisting of all twos. For $h=n+3$ the
additional pair uses the lists
$$
 (4\,3^n1\,0,\quad 2^{n+2}1),
$$
where exponents mean repetitions. The carries are four,
then four during the $n$ repeats, then two and one.
The second list differs from the all-twos list in its
final digit only, giving a different height. See
`cross_four`, `other_bridge`, `four_distinct` and the
[height-set identity](../lean-mathlib/CollatzAnalysis/FourthLayer.lean)
`two_shared`. The earlier counts at one and two rises
give the small cases by the recurrence.

## A lower bound from the third rise

For every $d\ge4$ and $h\ge3$,
$$
 D_d(h)\ge\binom{h+d-6}{d-3}.
$$
This has the same leading term as the exact eventual
polynomial. Start with $D_4(h)=h-2$. The recurrence
adds the two previous shortfalls and $B_d(h)-1\ge0$.
Pascal's identity propagates the bound. See `shortfall_lower`
in [FourthLayer](../lean-mathlib/CollatzAnalysis/FourthLayer.lean).

## What this determines

For fixed $j$, the difference of order $d-j$ of a
degree-$d$ polynomial determines all coefficients of
degrees $d$ through $d-j$. Indeed the kernel on
polynomials consists of those of degree below $d-j$.
Using the same total time as the variable, the theorem
therefore reduces these leading terms for arbitrarily
large $d$ to the one layer $m=\lceil4j/3\rceil$.
For example, the leading four terms need only the layer
with four falls. The exact coefficient argument uses
finite differences and does not require estimating the
growth rate of the higher multiplicities.

For the regular-language growth comparison see [the loop
note](loop_spacing.md#relation-to-earlier-work). For the
finite difference identities see [Mathlib's forward
difference file](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/ForwardDiff.html).
The sharp threshold comes from the degree of the overlap.
We have not established a priority claim.

**Open question** How accurately does the last-step correction
describe *all* heights above the cutoff $3^{t-d}$, when the
fall budget is allowed to grow with $t$?
