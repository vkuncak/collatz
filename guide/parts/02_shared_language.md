# Shared language and elementary proof tools

## Maps, clocks, and stopping times

Write $C$ for the ordinary map, with odd branch $3n+1$, and $T$ for
the shortcut map defined in Chapter 1. They have the same positive
convergence question, but different time counts. One odd shortcut
step replaces an odd $C$ step followed by its forced even step.

For positive odd $u$, the **odd accelerated map** is

$$
A(u)=\frac{3u+1}{2^{a(u)}},
\qquad a(u)=v_2(3u+1).
$$

The output is odd, and $a(u)\ge1$. If $u_{i+1}=A(u_i)$ and
$a_i=v_2(3u_i+1)$, put

$$
S_0=0,\qquad S_j=\sum_{i=0}^{j-1}a_i.
$$

Then $u_j=T^{S_j}(u_0)$. An accelerated step takes $a_i$
shortcut steps and $a_i+1$ ordinary $C$ steps. Statements about
“time” are ambiguous unless the convention is retained.

For the shortcut map define

$$
\tau(n)=\min\{t\ge0:T^t(n)=1\},
\qquad
\sigma(n)=\min\{t\ge1:T^t(n)<n\},
$$

with value $\infty$ if the relevant set is empty. The first is the
total stopping time; the second is the first descent time. In the
example from Chapter 1, $\tau(3)=5$ and $\sigma(3)=4$.

Let $O_t(n)$ be the number of odd inputs among
$n,T(n),\ldots,T^{t-1}(n)$. Define the first **coefficient crossing**
by

$$
\omega(n)=\min\{t\ge1:3^{O_t(n)}<2^t\}.
$$

Crossing concerns the multiplicative part of the affine formula.
The additive part still has to be paid. The report's broad crossing
theorem gives an effective range in which the two notions coincide;
Chapter 5 states it precisely.

**Theorem F1 (elementary; the global descent criterion).**
The Collatz conjecture is equivalent to $\sigma(n)<\infty$ for
every integer $n>1$.

**Proof.** If all orbits reach one, each $n>1$ eventually reaches
the smaller value one. Conversely, assume finite descent for every
$n>1$ and use strong induction. The base $n=1$ is solved. For
$n>1$, choose a positive iterate $m<n$. By the induction hypothesis
$m$ reaches one, and hence so does $n$. This proves the universal
statement. $\square$

The theorem is an exact interface. It does not itself make the
descent hypothesis easier than Collatz.

## Valuations, residues, and height

For a prime $p$ and nonzero integer $a$, $v_p(a)$ is the exponent of
$p$ in its factorization. Extend it to a nonzero rational $a/b$ by

$$
v_p(a/b)=v_p(a)-v_p(b).
$$

When useful set $v_p(0)=+\infty$. The **odd part** of a positive
integer is $n/2^{v_2(n)}$. Its bit length is
$1+\lfloor\log_2 n\rfloor$. Thus $2^L-1$ has bit length $L$,
whereas an integer in $[2^b,2^{b+1})$ has bit length $b+1$.
The density chapter's $b$ is a dyadic scale exponent.

The ring $\mathbb Z_{(p)}$ consists of rationals whose reduced
denominator is not divisible by $p$. Congruences in this ring are
meaningful: $r\equiv s\pmod{p^m}$ means $v_p(r-s)\ge m$.
For example, a rational with denominator a power of two has a
well-defined residue modulo every power of three. It need not be
an ordinary integer. This is the setting for the formal centers
$F^c(20)$ in Chapter 4.

For a reduced rational $a/b$ with $b>0$, a common multiplicative
height is $\max(|a|,b)$. A logarithmic or bit height takes its
logarithm. The inherited papers use both. A theorem involving a
height bound must specify which one it uses; exponentiating a
bit-height estimate changes its meaning substantially. Chapter 5
repeats the local conventions for each approximation interface.

Two congruences may be combined only after their compatibility is
checked. In particular, a binary parity cylinder and a modulus
$3^N$ condition are independent because their moduli are coprime.
This is an application of the Chinese remainder theorem, not an
independence assumption about a fixed integer's future.

## Finite words and their exact affine maps

A word $W=w_0\cdots w_{t-1}$ consists of zeros and ones in
chronological order. It is **actual at $n$** if

$$
w_j\equiv T^j(n)\pmod2
\quad(0\le j<t).
$$

The formal branches are $T_0(z)=z/2$ and
$T_1(z)=(3z+1)/2$. Compose them in the order indicated by $W$;
the resulting rational affine function is denoted $T_W$ even
before actualness has been checked.

**Theorem F2 (elementary; affine word formula).**
For every finite binary word $W$ of length $t$ and odd count $s$,

$$
T_W(z)=\frac{A_Wz+B_W}{D_W},
\qquad A_W=3^s,\quad D_W=2^t,\quad B_W\ge0.
$$

Starting with $(A,B,D)=(1,0,1)$, appending zero gives
$(A,B,2D)$ and appending one gives $(3A,3B+D,2D)$.
If the one positions are $d_1<\cdots<d_s$, numbered from zero,
then

$$
B_W=\sum_{i=1}^s 2^{d_i}3^{s-i}.
$$

**Proof.** The two recurrences follow by applying the corresponding
branch to $(Az+B)/D$. At an odd position $d_i$, the new numerator
term is $2^{d_i}$; each subsequent odd branch multiplies it by
three, giving the sum. The empty word starts the induction.
$\square$

Examples are

$$
T_{101}(z)=\frac{9z+7}{8},
\qquad
T_{111100}(z)=\frac{81z+65}{64},
\qquad
T_{0000}(z)=\frac z{16}.
$$

Word order is not interchangeable. The odd count determines $A_W$,
but the positions determine $B_W$. Much of the project's arithmetic
concerns exactly the information lost by retaining the count alone.

For an actual odd-accelerated itinerary,

$$
u_j=\frac{3^j u_0+\beta_j}{2^{S_j}},
\qquad
\beta_0=0,\qquad
\beta_{j+1}=3\beta_j+2^{S_j}.
$$

Later chapters also use a shifted source carry $C_j$ with initial
value 13. That $C_j$ is not this zero-initialized whole-orbit
intercept; its source and normalization are different.

## Terminal integrality certifies the entire parity prefix

It is possible to test actualness without replaying every branch.

**Theorem F3 (elementary; exact parity cylinder).**
For an integer $n$, a word $W$ is actual at $n$ if and only if

$$
A_Wn+B_W\equiv0\pmod{D_W}.
$$

Equivalently,

$$
n\equiv-B_W A_W^{-1}\pmod{2^t}.
$$

Consequently each word of length $t$ occurs on exactly one residue
class modulo $2^t$, and the $2^t$ words give a permutation of the
$2^t$ source residues.

**Proof.** Actual iteration gives an integral endpoint. For the
converse, split $W$ after a prefix $P$ of length $j$, with remaining
suffix $Q$. Its terminal numerator is

$$
A_Q(A_Pn+B_P)+2^j B_Q.
$$

Divisibility by $2^t$ implies divisibility of $A_Pn+B_P$ by $2^j$,
because $A_Q$ is odd. Thus every intermediate formal state is an
integer. Integrality of the next branch $z/2$ requires $z$ even,
and integrality of $(3z+1)/2$ requires $z$ odd. All branch guards
therefore hold.

The coefficient $A_W$ is odd and invertible modulo $2^t$, giving
one residue for each word. Every integer has exactly one actual
prefix, so these classes are disjoint and exhaustive. $\square$

**Corollary F4 (elementary; finite realization with odd congruences).**
Fix an odd positive modulus $M$ and a residue $a\bmod M$.
Every finite parity word $W$ occurs on one infinite positive
arithmetic progression satisfying $n\equiv a\pmod M$.
Its modulus is $M2^{|W|}$.

**Proof.** Apply the Chinese remainder theorem to the two coprime
moduli, then add positive multiples of their product. $\square$

This corollary is powerful but easy to misuse. It says that every
finite continuation is possible for **some** source. It does not
allow one already chosen source to choose its continuation. Nor
does it say that a compatible infinite collection has an ordinary
positive integer representative.

## Descent as an exact affine inequality

For an actual word with triple $(A,B,D)$,

$$
T_W(n)<n
\quad\Longleftrightarrow\quad
(D-A)n>B.
$$

Thus $A<D$ is necessary for strict descent, and for a fixed such
word it is enough to take $n>B/(D-A)$. This proves a whole
progression after any finite exceptional range has been checked.

In logarithmic notation, put $\kappa=\log_2 3$ and

$$
\Delta_t=t-\kappa O_t.
$$

The multiplicative coefficient is $2^{-\Delta_t}$. A positive
deficit $\Delta_t$ means multiplicative contraction. It does not
alone bound the normalized offset, which depends on the order
of the odd positions.

The exact product identity along an actual positive trajectory is

$$
\log_2\frac{T^t(n)}n
=
\kappa O_t-t+
\sum_{\substack{0\le j<t\\T^j(n)\text{ odd}}}
\log_2\left(1+\frac1{3T^j(n)}\right).
$$

It follows simply by multiplying the ratio at each step. It is
especially useful under a no-descent hypothesis: if every retained
state is at least a specified threshold, every additive correction
has a uniform upper bound. The density and least-counterexample
criteria later in the guide use this observation.

## Mergers and the original target

Two sources $x,y$ **merge** if

$$
T^u(x)=T^v(y)
$$

for some nonnegative integers $u,v$. They then have the same
eventual behavior. The relation is symmetric and transitive:
after a shared state the future is deterministic, and two meetings
through a third trajectory can be aligned at its later meeting
time.

There are three useful special cases:

- A **forward reduction** has $v=0$: an actual iterate of $x$ is
  the smaller source $y$.
- A **direct ancestor reduction** has $u=0$: the smaller source
  $y$ reaches $x$.
- A **genuine two-arm merger** uses positive lengths on both
  arms.

For example,

$$
T^4(128)=8=T^3(20),
$$

so 128 merges with 20 even though the displayed forward segment
from 128 does not visit 20. A certificate needs actual words on
both arms, positive integer endpoints and a valid ordering
$y<x$ in the intended induction domain.

Suppose a source $x$ has first grown to $z>x$. A search finding
$y<z$ is insufficient: the obligation is still $y<x$. Losing
that original threshold is one of the most common false
simplifications of a merger argument.

The same issue applies to a restricted family. Descent of every
member of $\{N_r\}$ below itself need not prove convergence of
that family if the smaller endpoints leave it and have not
otherwise been solved. Strong induction on **all** integers can
use all smaller targets, but only if the reduction statement has
been proved for all integers. Chapter 4 explains how a sufficient
induction domain avoids this ambiguity.

## Inverse words

The inverse operations are

$$
E(z)=2z,\qquad O(z)=\frac{2z-1}{3}.
$$

On positive integers, $E$ is always an actual even predecessor.
The odd predecessor $O$ is valid precisely when $z\equiv2\pmod3$;
its value is then a positive odd integer. Inverse words are
written in the chronological order in which they are applied
backward from the meeting point. Reversing that order gives
the corresponding forward word.

An inverse word $J$ of total length $d$ with $k$ odd inversions
has the form

$$
J(z)=\frac{2^d z-C_J}{3^k},\qquad C_J\ge0.
$$

Appending $E$ doubles $C_J$. Appending $O$ changes it to
$2C_J+3^k$ and increases $k$ by one.

**Theorem F5 (elementary; terminal inverse integrality).**
For a positive integer input $z$, if $J(z)$ is an integer,
every intermediate inverse state is an integer, every inverse
guard holds, and $J(z)$ is a positive actual ancestor of $z$.

**Proof.** Every intermediate formal denominator is a power of
three. If one state has negative 3-adic valuation, multiplication
by two preserves that negative valuation. Applying $O$ decreases
it by one: when $v_3(s)<0$, one has
$v_3(2s-1)=v_3(s)$. Integrality could never recover. Thus an
integral terminal state forces all intermediate states to be
integral.

Starting from a positive integer, an integral $O$ step has input
at least two and output at least one, and its output is odd.
An $E$ step has positive even output. These are exactly the
forward guards in reverse order. $\square$

The theorem validates a supplied word. It says nothing about
how to find a word that is small enough, belongs to $S$, or
exists uniformly over a source family.

## Dyadic completion and the ordinary-integer distinction

A 2-adic integer can be described by one compatible residue
modulo $2^t$ for every $t$. Compatibility means that the residue
at precision $t+1$ reduces to the one at precision $t$. Its
binary expansion can continue indefinitely to higher powers
of two.

Ordinary nonnegative integers form only a special subset:
their binary expansions eventually have zero high digits.
Negative integers and many nonintegral rationals with odd
denominator also define 2-adic integers.

By Theorem F3, every infinite parity word determines a unique
2-adic starting point. If its one positions are
$d_1<d_2<\cdots$, the point is

$$
n=-\sum_{i\ge1}\frac{2^{d_i}}{3^i}
\qquad\text{in }\mathbb Z_2.
$$

To see the formula, invert the finite affine identity:

$$
n=\frac{2^t T^t(n)}{3^{O_t}}
-\sum_{i=1}^{O_t}\frac{2^{d_i}}{3^i}.
$$

The first term tends to zero 2-adically as $t$ grows. This is
the inverse parity coding studied by Bernstein and Lagarias;
the rational and symbolic chapter gives its more delicate
implications.

For the all-odd word, the sum gives $n=-1$. Every finite
all-odd prefix also occurs at positive integers, such as
$2^h-1$ for a prefix of length $h$. These facts are consistent:
the fixed positive sources change as the required prefix grows.

For the repeated word $111100$, the affine fixed point is
$-65/17$, and

$$
(111100)^h\text{ actual at }n
\quad\Longleftrightarrow\quad
2^{6h}\mid17n+65.
$$

A fixed positive integer cannot satisfy this divisibility for
all $h$. Allowing the word to exit and switch to another
pattern creates a new problem: the finite countdown for one
center can reset at the next. This distinction runs through
the later symbolic and endpoint work.

## Finite arithmetic, semidecision, and uniform coverage

For a fixed pair of words, merger existence is an exact
linear Diophantine problem with congruence and inequality
constraints. Chapter 4 supplies its complete compiler.

If all finite word pairs are enumerated, a valid certificate
will eventually be found **when one exists**. This is a
semidecision procedure. Failure of every search up to some
budget proves only failure within that budget.

Uniform coverage can be established by a finite exhaustive
partition whose leaves all close, by an induction over
unbounded families, or by a complete residual transition
system whose unresolved paths are well founded. It can also
be established by proving that any infinite unresolved
branch fails to represent a positive integer, provided all
the relevant branches are accounted for.

A density-one cover does not imply a complete cover. A
well-founded recursion that is allowed to return “unresolved”
does not imply successful certificate construction. A finite
quotient graph can admit paths that have no positive-integer
realization. These are mathematical differences, not
implementation details.

Core sources for this chapter are the report's
[dyadic foundations](../research_report/sections/background_dyadic.tex),
[guarded descent](../research_report/sections/guarded_descent.tex),
[arithmetic reductions](../research_report/sections/arithmetic_reductions.tex),
and the later
[generalized certificate proof](../research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md).
For the classical conjugacy, see
[Bernstein and Lagarias](https://websites.umich.edu/lagarias/doc/bernstein.pdf).
