# Shared language and elementary proof tools

## Maps, clocks, and stopping times

For $n\in\mathbb Z_{>0}$ define the ordinary Collatz map

$$
C(n)=
\begin{cases}
n/2,&n\text{ even},\\
3n+1,&n\text{ odd}.
\end{cases}
$$

Write $T$ for the shortcut map defined in Chapter 1. The maps $C$ and
$T$ have the same positive convergence question, but different time
counts. One odd shortcut step replaces an odd $C$ step followed by its
forced even step.

For each positive odd integer $u$, define the **odd accelerated map**
$A$ and its division count $a$ by

$$
a(u)=v_2(3u+1),\qquad
A(u)=\frac{3u+1}{2^{a(u)}}.
$$

Then $a(u)\ge1$ and $A(u)$ is odd. Fix a positive odd starting value
$u_0$. For every $i\in\mathbb Z_{\ge0}$ define

$$
u_{i+1}=A(u_i),\qquad a_i=a(u_i),
$$

and for every $j\in\mathbb Z_{\ge0}$ define the cumulative shortcut
count

$$
S_0=0,\qquad S_j=\sum_{i=0}^{j-1}a_i\quad(j\ge1).
$$

Then $u_j=T^{S_j}(u_0)$. The $i$th accelerated step takes $a_i$
shortcut steps and $a_i+1$ ordinary $C$ steps. Statements about
“time” are ambiguous unless the convention is retained.

For each $n\in\mathbb Z_{>0}$ define the shortcut total stopping time
$\tau(n)$ and first descent time $\sigma(n)$ by

$$
\tau(n)=\min\{t\in\mathbb Z_{\ge0}:T^t(n)=1\},
\qquad
\sigma(n)=\min\{t\in\mathbb Z_{\ge1}:T^t(n)<n\},
$$

with value $\infty$ if the relevant set is empty. In the example from
Chapter 1, $\tau(3)=5$ and $\sigma(3)=4$.

For $n\in\mathbb Z_{>0}$ and $t\in\mathbb Z_{\ge0}$, let $O_t(n)$
denote the number of odd values among
$n,T(n),\ldots,T^{t-1}(n)$; by convention $O_0(n)=0$. For each
$n\in\mathbb Z_{>0}$ define the first **coefficient crossing** by

$$
\omega(n)=\min\{t\in\mathbb Z_{\ge1}:3^{O_t(n)}<2^t\},
$$

again with value $\infty$ if the set is empty.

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

For a prime $p$ and a nonzero integer $a$, let $v_p(a)$ denote the
exponent of $p$ in the prime factorization of $a$. For nonzero integers
$a,b$, extend the notation to the nonzero rational number $a/b$ by

$$
v_p(a/b)=v_p(a)-v_p(b).
$$

When zero is included, set $v_p(0)=+\infty$. For
$n\in\mathbb Z_{>0}$, define its **odd part** by
$n/2^{v_2(n)}$. Its bit length is
$1+\lfloor\log_2 n\rfloor$. Thus $2^L-1$ has bit length $L$,
whereas an integer in $[2^b,2^{b+1})$ has bit length $b+1$.
The density chapter's $b$ is a dyadic scale exponent.

For a prime $p$, the ring $\mathbb Z_{(p)}$ consists of rationals
whose reduced denominator is not divisible by $p$. For
$r,s\in\mathbb Z_{(p)}$ and $m\in\mathbb Z_{\ge0}$, define

$$
r\equiv s\pmod{p^m}
\quad\Longleftrightarrow\quad
v_p(r-s)\ge m,
$$

with the convention $v_p(0)=+\infty$ from above.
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

Fix an integer $t\ge0$ and a binary word
$W=(w_0,\ldots,w_{t-1})\in\{0,1\}^t$; for $t=0$, $W$ is the empty
word. The index $j$ records shortcut time, so the letters are listed
in chronological order. Define the **odd count** of $W$ by

$$
s(W)=\sum_{j=0}^{t-1}w_j.
$$

For $n\in\mathbb Z_{>0}$, say that $W$ is **actual at $n$** if

$$
w_j\equiv T^j(n)\pmod2
\quad\text{for every }j\in\{0,\ldots,t-1\}.
$$

Define rational branch maps on $\mathbb Q$ by
$T_0(z)=z/2$ and $T_1(z)=(3z+1)/2$. The **formal map associated with
$W$** is the ordered composition

$$
T_W=T_{w_{t-1}}\circ\cdots\circ T_{w_0},
$$

with $T_W$ equal to the identity when $t=0$. This definition is
formal: it makes sense before $W$ has been shown to be actual at any
integer source.

**Theorem F2 (elementary; affine word formula).**
Let $t\ge0$ and $W\in\{0,1\}^t$. Put $s=s(W)$. There is a unique
integer $B_W\ge0$ such that

$$
T_W(z)=\frac{A_Wz+B_W}{D_W},
\qquad A_W=3^s,\quad D_W=2^t.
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

For the odd-accelerated sequence $(u_j)_{j\ge0}$ and cumulative
counts $(S_j)_{j\ge0}$ defined above, define integers $(\beta_j)_{j\ge0}$
recursively by

$$
\beta_0=0,\qquad
\beta_{j+1}=3\beta_j+2^{S_j}\quad(j\ge0).
$$

Then, for every $j\ge0$,

$$
u_j=\frac{3^j u_0+\beta_j}{2^{S_j}}.
$$

Later chapters also use a shifted source carry $C_j$ with initial
value 13. That $C_j$ is not this zero-initialized whole-orbit
intercept; its source and normalization are different.

## Terminal integrality certifies the entire parity prefix

It is possible to test actualness without replaying every branch.

**Theorem F3 (elementary; exact parity cylinder).**
Let $t\ge0$, let $W\in\{0,1\}^t$, and let $n\in\mathbb Z_{>0}$.
Then $W$ is actual at $n$ if and only if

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

Let $n\in\mathbb Z_{>0}$ and let $W\in\{0,1\}^t$ be actual at $n$.
Write $(A,B,D)=(A_W,B_W,D_W)$. Then

$$
T_W(n)<n
\quad\Longleftrightarrow\quad
(D-A)n>B.
$$

Thus $A<D$ is necessary for strict descent, and for a fixed such
word it is enough to take $n>B/(D-A)$. This proves a whole
progression after any finite exceptional range has been checked.

Put $\kappa=\log_2 3$. For $n\in\mathbb Z_{>0}$ and
$t\in\mathbb Z_{\ge0}$, define the **coefficient deficit**

$$
\Delta_t(n)=t-\kappa O_t(n).
$$

The multiplicative coefficient of the actual length-$t$ affine word
is $2^{-\Delta_t(n)}$. A positive deficit $\Delta_t(n)$ means
multiplicative contraction. It does not alone bound the normalized
offset, which depends on the order of the odd positions.

For every $n\in\mathbb Z_{>0}$ and $t\in\mathbb Z_{\ge0}$, the exact
product identity along the first $t$ shortcut steps is

$$
\log_2\frac{T^t(n)}n
=
\kappa O_t(n)-t+
\sum_{\substack{0\le j<t\\T^j(n)\text{ odd}}}
\log_2\left(1+\frac1{3T^j(n)}\right).
$$

It follows simply by multiplying the ratio at each step. It is
especially useful under a no-descent hypothesis: if every retained
state is at least a specified threshold, every additive correction
has a uniform upper bound. The density and least-counterexample
criteria later in the guide use this observation.

## Mergers and the original target

For positive integers $x,y\in\mathbb Z_{>0}$, say that $x$ and $y$
**merge** if there exist $u,v\in\mathbb Z_{\ge0}$ such that

$$
T^u(x)=T^v(y).
$$

They then have the same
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

Fix an integer $d\ge0$ and a word
$J=(J_0,\ldots,J_{d-1})\in\{E,O\}^d$, listed in the order in which the
inverse operations are applied from the meeting point. Let $k(J)$ be
the number of letters equal to $O$, and define
$J(z)=J_{d-1}\circ\cdots\circ J_0(z)$, with the identity map for
$d=0$. Then there is a unique integer $C_J\ge0$ such that

$$
J(z)=\frac{2^d z-C_J}{3^{k(J)}}.
$$

Appending $E$ doubles $C_J$. Appending $O$ when the current word has
$k$ odd inversions changes the intercept to $2C_J+3^k$ and increases
the odd-inversion count to $k+1$.

**Theorem F5 (elementary; terminal inverse integrality).**
Let $J$ be a finite inverse word as above and let
$z\in\mathbb Z_{>0}$. If $J(z)$ is an integer,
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
