# An obstruction to descent by finitely many shifted valuations

Let $F$ be the first-return map on indices $k$, with section point
$27k+20$. Consider both normalized maps from
[SingleClass.lean](../../lean/Collatz/SingleClass.lean),
`SingleClass.R` and `Selected.direct.retainedStep`.
It also works for [both accelerations](ACCELERATION.md), even with
starting indices restricted to the smaller retained set $H$.

**Main point.** One can prescribe a finite collection of shifted
valuations, with any primes, before looking for growing runs.
There are then arbitrarily long runs on which the exact valuations
stay bounded and repeat periodically. Both normalized maps agree
with $F$ throughout. Congruence guards and arbitrary coefficients
on the valuations do not remove the obstruction.

## Precise statement

A profile $P(k)$ consists of residues modulo finitely many fixed
positive moduli and finitely many exact valuations

$$
 v_p(f(k)),\qquad f\in\mathbb Q_p[X]\setminus\{0\},
$$

with the prime allowed to depend on the entry. Use $v_p(p)=1$ and
$v_p(0)=+\infty$. In particular one can take any finite list of
integer affine forms $Ak+B$, including shifts in the section point
$27k+20$ or in the compressed coordinate $(k+45)/128$ on
$k\equiv83\pmod{128}$. Residues of these integral coordinates
can also be read from residues of $k$ after clearing denominators.

Let $V$ be a rank on positive indices of $H$, taking values in
any totally ordered set. Assume that **on each fixed profile** it
is eventually nondecreasing with the index. The threshold may
depend on the profile. This includes an arbitrary function of the
profile alone, a positive multiple of $\log k$ plus an arbitrary
function of the profile, or any choice of nonnegative coefficient
of $\log k$ and additive term determined by that profile.

**Theorem.** Fix $P,V$, a factor $A\ge2$ and
$0<\epsilon<\kappa-1$, where $\kappa=\log_2 3$. There exist
positive constants $c,\delta$ and a fixed finite cyclic list of
profiles with finite valuation entries such that for every sufficiently
large $X$ there are at least $X^\delta$ distinct indices
$k_0\in[X,2X)$ with the following properties for some
$n\ge c\log_2 X$.

1. The five maps have a common orbit segment $k_0,\ldots,k_n$
   in $H$, and $P(k_i)$ follows the cyclic list from some phase.
2. Every step satisfies $k_{i+1}>A k_i$, and
   $k_n\ge k_0^{\kappa-\epsilon}$.
3. $V(k_i)\ge V(k_0)$ for every $1\le i\le n$.

In particular these ranks cannot guarantee strict descent on every
large start within a fixed number of iterations, within a finite
deadline determined by the profile, or even within a deadline
$o(\log k)$ on each fixed profile. All the starts in the theorem
use a single finite set of profiles. The statement allows a change
of the rank between phases, including a decrease from a high value
at an intermediate phase.

## Expanding first returns with no change of representative

Here $H$ consists of indices $k\equiv83\pmod{128}$ for which
$F(k)=F(j)\ge j$ for some positive $j$. In particular, if $k$
is in this class and $F(k)\ge k$, use $j=k$. Both normalizations
fix an input in $H$. Thus when consecutive indices of an $F$ path
belong to $H$, both normalized maps follow that step.

Write $k=128m+83$, $3m+2=2^\lambda w$ with $w$ odd. The
[single-class formula](../odd-landing-2026-12-12/UNIVERSAL.md)
gives the branch with final parity $b\in\{0,1\}$ exactly when

$$
 3^{\lambda+b+3}w\equiv1\pmod4.
$$

Indeed $27k+20=1152(3m+2)-43$. The shortcut word $1000000$
visits residues $17,22,11,19,23,25,26$ modulo 27, ending at
$27(3m+2)-1$. The next $\lambda$ odd inputs stay in residue
26. The final $0,b$ go through 13 to 20. Consequently

$$
 4F(k)+3=3^{\lambda+b}w,\qquad
 F(k)=B_b(k)=s_b(k+7/3)-3/4,\qquad
 s_b=\frac{3^{\lambda+b+1}}{2^{\lambda+9}} .
$$

The shifted map in the variable $z=k+7/3$ is
$z\mapsto s_b z+19/12$. For large $\lambda$, both slopes exceed
$A$, and $B_b(k)>A k$ at every positive input on the branch.

## A rational period avoiding the prescribed roots

Let $\mathcal P$ contain 2, 3, all test primes and all prime
divisors of the moduli. Put

$$
 m_*=\operatorname{lcm}\{p-1:p\in\mathcal P,\ p>3\},
$$

taking the empty least common multiple to be one. Use the same
$\lambda$ at each phase and a cyclic list $b_i$ of length $m_*$
with one 1 and all other entries 0. Write $g=\lambda+9$.

The composition of these rational affine maps starting at any
phase has multiplier

$$
 S=3^O/2^G,\qquad
 O=m_*(\lambda+1)+1,\qquad G=m_*g .
$$

Its unique rational fixed point $\alpha_i$ at phase $i$ satisfies
$B_{b_i}(\alpha_i)=\alpha_{i+1}$ with cyclic subscripts.
All $\alpha_i$ are integral at every prime of $\mathcal P$.
Indeed each branch in the original $k$ coordinate has integer
numerator over $2^g$. The fixed-point denominator divides
$2^G-3^O$, a unit at 2 and 3. For each remaining test prime
$2^G\equiv1$ and $3^O\equiv3\pmod p$. The difference is again
a unit. This choice of period prevents a denominator obstruction
even when the guards use several odd primes.

For each phase the shifted fixed value satisfies

$$
 \alpha_i+7/3=-\frac{19}{12}\sum_{j\ge1}
 \frac{1}{s_{b_i}s_{b_{i+1}}\cdots s_{b_{i+j-1}}}.
$$

This follows by iterating the inverse shifted affine recurrence,
since the slopes exceed one. The series here is real. Increasing
$\lambda$ by one multiplies every slope by $3/2$. Thus at each
phase the fixed value is strictly increasing towards $-7/3$.
Each of the finitely many nonzero test polynomials has only finitely
many roots in its field. We may therefore take $\lambda$ arbitrarily
large while avoiding all of them at all phases. The rational points
are negative. Their role is to specify congruences for positive
inputs.

## Exact positive replays

The rational recurrence yields the binary guards through the identity

$$
 3\alpha_i+7=2^{\lambda+7}
       \frac{4\alpha_{i+1}+3}{3^{\lambda+b_i}} .
$$

The quotient on the right is odd in $\mathbb Z_2$. Multiplying
that quotient by $3^{\lambda+b_i+3}$ gives
$27(4\alpha_{i+1}+3)\equiv1\pmod4$. Therefore a positive
integer $k$ agreeing with $\alpha_i$ modulo $2^g$ belongs to
$83\bmod128$, has $v_2(3k+7)=\lambda+7$, and uses exactly the
desired branch. This also proves $k\in H$.

For each $p\in\mathcal P$ choose precision $e_p$ high enough that
agreement with $\alpha_i$ modulo $p^{e_p}$ gives the same residue
tests at $p$ and the same polynomial valuations at $p$ for every
phase $i$. Such precision exists by continuity and nonvanishing,
since each nonzero $p$-adic number has locally constant valuation.
Take $e_2\ge g$ and let $C=\prod p^{e_p}$.

For any starting phase and any $n$, impose these congruences,
raising the binary precision by $gn$. By CRT they give a single
progression of step $C2^{gn}$. At each step the difference from
the next rational phase is exactly the previous difference
multiplied by $s_{b_i}$. This loses $g$ bits at 2 and loses no
precision at any odd prime. Induction gives the prescribed profile
and branch at times 0 through $n$, including membership of the
last point in $H$. Hence both normalized maps agree with the
constructed $F$ segment. For $\lambda\ge1$ each phase has
$3(k+45)=2^{\lambda+7}w+128$ on this branch. Thus $v_2(k+45)=7$
throughout, and both accelerations also agree since their guards
require at least 12 factors of two. In particular the raw first-return word
on each step is fixed by the phase, with length $g$.

## Many starts and no early rank drop

Choose $0<\delta<1/2$ small and $\lambda$ sufficiently large,
with all the avoidance and expansion conditions above, so that

$$
 (1-2\delta)\frac{\log_2 s_0}{g}>
 \kappa-1-\epsilon .
$$

This is possible since $\log_2 s_0/g\to\kappa-1$. Set
$n=\lfloor(1-2\delta)\log_2 X/g\rfloor$. For each phase the
progression contains at least $X^{2\delta}/C-1\ge X^\delta$
starts in $[X,2X)$ for large $X$. Each gains a factor at least
$s_0^n$. The strict exponent margin and $k_0<2X$ imply the
stated power bound, and $n\ge c\log_2 X$ for some fixed $c>0$.

For each phase take the maximum of $V$ on its finite set of starts
in this interval. Choose the phase with the smallest such maximum.
Every later index of every replay starting in that phase is above
$2X$. Its profile is one of the phases, so its rank is at least
the maximum for that phase by eventual monotonicity, once $X$
exceeds the finitely many thresholds. This dominates the initial
rank of every chosen start, proving the theorem.

Even without monotonicity, a nonnegative integer rank of size
$o(\log k)$ on every fixed profile cannot decrease strictly at every
large input. A replay would cost at least $n$ units of rank while its
starting value is $o(n)$ on the finite set of profiles. The same proof
works for descent within a positive bounded number of steps per
profile, since the maximum over the finite list is constant.

The argument does not address infinitely many moving centers, ranks
that oscillate arbitrarily with size inside a single profile, or
descent after an unrestricted wait. Each positive replay has a
finite prescribed horizon. No infinite nonconverging orbit is
asserted.

Run `python3 -B check_obstruction.py` for two exact examples.
The [checker](check_obstruction.py) computes rational periods,
constructs positive lifts, and follows every shortcut step to each
first return. It tests a sample rank, including a valuation centered
at a rational phase from a different parameter. The proof above
does not depend on those examples.
