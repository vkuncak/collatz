# Exact counting polynomials at a fixed fall count

[Guide](../guide/fixed_falls.md) · [Chapter 16](../lean/book/Chapter16.html) ·
[Core Lean](../lean/Collatz/FallDigits.lean) · [Mathlib verification](../lean-mathlib/README.md#fixed-fall-counts) ·
[Independent computation](../research_directions/isolated-peaks-2026-12-14/fibers.py)

The [high-start proportion](many_peaks.md) controls the cost
of insisting on unique heights. To recover the exact number of
repetitions we compare the affine constants of two parity words
and keep the number of falls fixed.

## The counting theorem

Let $d,h\ge0$, $t=h+d$. Take **all** starts
$2^t\le x<2^{t+1}$ having exactly $d$ falls in their first
$t$ shortcut steps. Write $m(y)$ for the number of these
starts reaching $y$ at step $t$. The set of heights is
$Y=\{y:m(y)>0\}$. Define
$$
 U_d(h)=|Y|,\qquad U_{d,k}(h)=|\{y\in Y:m(y)=k\}|.
$$
The band varies with $h$. Multiplicity counts witnesses in this
one band and one layer. No earlier column is included.

**Theorem.** Fix $d$ and any rational weight function $w$
on the nonnegative integers. Set
$$
 L=(d+1)(d+2),\qquad H=(d+1)L.
$$
There is a polynomial $P\in\mathbb Q[X]$ of degree at most $d$
such that, whenever $h=H+x$ with $x\ge0$ an integer,
$$
 \sum_{y\in Y}w(m(y))=P(x).
$$
Constant weight one gives $U_d$. An indicator gives $U_{d,k}$
for any $k$. This holds with the **same** threshold for all
multiplicities. The first $d+1$ values from that threshold
suffice to compute every later value.

[`total_formula`, `distinct_formula`, `histogram_formula` and
`actual_formula`](../lean-mathlib/CollatzAnalysis/FiberPolynomial.lean)
establish the result. [BandFibers](../lean-mathlib/CollatzAnalysis/BandFibers.lean)
identifies both the height set (`all_heights`) and each multiplicity
(`all_witnesses`) with actual iterations from the specified band.
The bound on $H$ is sufficient and can be much larger than the
first index of polynomial behavior.

## One digit per rise

Read the parity word in execution order. At the $i$-th rise,
numbered from zero, let $a_i$ be the number of earlier falls.
Then $0\le a_0\le\cdots\le a_{h-1}\le d$. The last $d-a_{h-1}$
falls are implicit. For $h=0$ the only word is all falls.
This parametrization is bijective. With the affine convention
$2^t T^t(x)=3^h x+C$, the rise at position $i+a_i$ gives
$$
 C=\sum_{i=0}^{h-1}2^{i+a_i}3^{h-1-i}.
$$
Read the digits in reverse order, beginning with $a_{h-1}$.
[FallDigits](../lean/Collatz/FallDigits.lean) proves the inverse
maps (`normal`, `assembled`) and this evaluation (`col_value`).

Each word has one source $X$ below $2^t$ and gives its least
permitted endpoint $R$ there, with $0\le R<3^h$. The same
word from $X+2^t$ reaches $R+3^h$. Since two is a unit modulo
$3^h$, equal heights in the band are precisely equal affine
constants **modulo $3^h$** (`output_eq`). In particular
$U_d(h)$ also counts the different ternary residues in the
[fixed-count entropy problem](../research_directions/inverse-competition-2026-12-13/ENTROPY.md).

## A finite carry for equality

For the observed word use digits $a$, and for a rival use
digits $b$. Start at $(s,q)=(d,0)$. For each observed digit
choose any $0\le b\le s$. Accept the transition precisely
when the following quotient is an integer, then update
$$
 q'=(2^a-2^b+2q)/3,\qquad s'=b .
$$
Every state at the end is accepting. With $n$ digits remaining,
the invariant tests whether $3^n$ divides $C_a-C_b+2^n q$,
where the constants are for the remaining lists. Splitting
off one digit gives three times the difference of the two
tail constants plus $2^{n-1}(2^a-2^b+2q)$. Division by three
is possible exactly on the indicated transition. The resulting
test is the invariant at $n-1$, and the final modulus is one.

The carry always satisfies $|q|\le2^d$, independently of $h$.
Sum over every legal choice of $b$, preserving the number of
paths. Each path specifies one rival. The observed word is one
of them. This is the executable [`multiplicity`](../lean/Collatz/FiberCarry.lean)
with the [Mathlib interpretation `mult_eq`](../lean-mathlib/CollatzAnalysis/DigitLists.lean).

## Stability inside a long block

**Lemma.** For a digit $a$ repeated at least $L$ consecutive
times, one extra copy does not change the multiplicity. The
surrounding digits are arbitrary subject to the given bounds.

**Proof.** Hold $a$ fixed and put $D_s=2^a-2^s$. Give the
state $(s,q)$ the integer rank
$$
 s(d+2)+
 \begin{cases}
  0 & q=D_s,\\
  d+1-\nu_2(|q-D_s|)& q\ne D_s .
 \end{cases}
$$
Here $|q-D_s|<2^{d+1}$. The rank lies in $[0,L)$.
Every decrease in $s$ decreases this rank. A transition with
$b=s$ satisfies $3(q'-D_s)=2(q-D_s)$. It is a loop at $D_s$
and otherwise gains a factor of two in the nonzero difference,
again decreasing the rank.

There is a separate sign constraint. If $q<D_s$, then
$q'<D_b$ for every accepted choice since $D_b\ge D_s$.
At $q=D_s$, leaving the loop also gives $q'<D_b$. Thus no
path can reach a second loop after leaving the first.

For paths of length at least $L$ in this block there must be
a loop. Its repetitions are consecutive. Inserting one copy
or removing one from the longer paths is a bijection, with
the same initial and final states. So it preserves the count
of completions through any fixed suffix. Equivalently, below
$D_s$ the count becomes zero by the current rank. At a loop
only the loop term then survives. Away from a loop use induction
on the rank in every term of the recurrence. This second form
is the proof in [CarryRank](../lean/Collatz/CarryRank.lean) and
[LongDigit](../lean/Collatz/LongDigit.lean), culminating in
`long_digit`.

## Recovering the polynomial

Give each observed digit list weight $w(m)/m$ where $m$ is
its multiplicity. This counts the height with weight $w(m)$
after summing over lists, even if its witnesses look very
different. See [FiberWeights](../lean-mathlib/CollatzAnalysis/FiberWeights.lean).

One can see the polynomial by capping the $d+1$ block lengths
at $L$. Each record has a fixed multiplicity by the lemma.
At $h\ge H$ every realizable record has $j\ge1$ saturated
entries. If its lengths sum to $s$, there are
$\binom{h-s+j-1}{j-1}$ ways to distribute the extra letters.
This is a polynomial of degree $j-1\le d$.

The Lean argument uses differences instead. For a fixed
prefix $u$ and remaining digit ceiling $e$, let $A_e(u,n)$
sum the list weights over completions of length $n$. When
$e\ge1$, split by whether the next digit is $e$:
$$
 A_e(u,n+1)=A_{e-1}(u,n+1)+A_e(ue,n).
$$
For $e=0$ omit the first term. Write $\Delta f(n)=f(n+1)-f(n)$.
Induct on $e$ to prove $\Delta^{e+1} A_e(u,n)=0$ for
$n\ge(e+1)L$, uniformly in $u$. After $e$ differences the
first term has vanished for $n\ge eL$. Shifting once is then
equivalent to appending an $e$. After $L$ such shifts, one more
append changes nothing. This proves the induction, including
the case $e=0$. See [ShiftedCounts](../lean-mathlib/CollatzAnalysis/ShiftedCounts.lean).

For the resulting total $f(h)$ the Gregory–Newton formula gives
$$
 f(H+x)=\sum_{i=0}^d\binom xi\Delta^i f(H).
$$
[CountInterpolation](../lean-mathlib/CollatzAnalysis/CountInterpolation.lean)
uses Mathlib's `shift_eq_sum_fwdDiff_iter` and writes the
binomials as rational polynomials using falling factorials.

## Two falls give exactly one lost height per rise

See the [general last-step bound](last_step_counts.md) and
the [Lean proof of the complete two-fall histogram](../lean-mathlib/CollatzAnalysis/DoubleHeights.lean).

For $d=2$ the first difference of rival lists must be $2$ against
$0$, since the digits have to be congruent modulo two when
the carry is zero. All common earlier digits must be $2$.
Orient that difference with $2$ first. The new carry is one.
The second list must continue with zeros. The first must use
ones since $2^a-1+2$ is divisible by three only for $a=1$
in this alphabet. The carry stays one.

Hence the pairs, written in reverse digit order and with
exponents denoting repetition, are exactly
$$
  (2^{h-r}1^r,\quad 2^{h-r-1}0^{r+1}),\qquad 0\le r<h .
$$
These pairs are disjoint. The first zero determines a list on
the right, the last two determines a list on the left, and
their final digits differ. Thus $h$ heights occur twice, no
height occurs more often, and
$U_2(h)=\binom{h+2}{2}-h$ for every $h\ge0$.
For $d=0,1$ no distinct pair passes the first-difference test.
With $t=16$ and at most two falls, the layers have disjoint
height ranges by [the budget test](many_peaks.md#from-a-height-threshold-to-words).
This accounts for all 14 lost heights in the numerical example.

## Computing all lengths without enumerating the starts [NoLean]

The [independent program](../research_directions/isolated-peaks-2026-12-14/fibers.py)
works with a vector listing reachable states with repetitions.
For each possible observed digit, in order $d,d-1,\ldots,0$,
iterate the transition until the vector stops changing.
The proof of stability applies to every final state separately.
If a vector first remains fixed at block length $l$, the
choices $0,\ldots,l-1$ contribute once each and all lengths
$\ge l$ contribute $z^l/(1-z)$. Multiplying by $1-z$ at each
stage keeps integer polynomial numerators. Grouping the final
vectors by size $k$ and dividing by $k$ gives
$$
 \sum_{h\ge0}U_{d,k}(h)z^h=\frac{Q_{d,k}(z)}{(1-z)^{d+1}}.
$$
The program checks exact division and $\sum kQ_{d,k}=1$.
Its [table](../research_directions/isolated-peaks-2026-12-14/fibers.txt)
includes computations at a million rises. Direct iteration
checks all 117 layers with $0\le d\le8$, $h+d\le16$.
These computations are separate from the uniform Lean proof.

## Comparison with earlier work

The parity correspondence goes back to
[Terras](https://doi.org/10.4064/aa-30-3-241-252) and
[Everett](https://doi.org/10.1016/0001-8708(77)90087-1).
The affine expansion is standard. For arithmetic with
rational bases see [Akiyama, Frougny and Sakarovitch](https://doi.org/10.1007/s11856-008-1056-4)
and [Marsault and Sakarovitch](https://arxiv.org/abs/1208.5412v2).
In [the base $3/2$ halving problem](rational_digits.md) the
digits describe a number. Here they record cumulative falls
in a parity word. A bounded carry gives a finite comparison.
The additional conclusion depends on the order of these digits
and the inability to visit two different loops in one run.

For comparison [Leen, Theorem C and §6](https://doi.org/10.5281/zenodo.23268832)
and our [entropy calculation](../research_directions/inverse-competition-2026-12-13/ENTROPY.md)
concern exponential rates. At fixed $d$, $h/(h+d)\to1$ and
the entropy rate in bits per step is zero. This leaves the
individual counting polynomials undetermined. We have not
established a literature priority claim.

**Open question** How does the largest multiplicity over all
rise counts depend on $d$? For each fixed $d$ the capped
records give a finite search. The present argument does not
supply the asymptotic rate in $d$.
