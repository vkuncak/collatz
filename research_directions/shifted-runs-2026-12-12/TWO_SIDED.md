# Distinct parity factors on both sides of a low state

Use the shortcut map on positive integers. A length-$L$ factor at
time $i$ consists of the parities of the inputs at times $i$ through
$i+L-1$. Put $\kappa=\log_2 3$ and $\lambda=\kappa-1$.

**Local lemma.** Suppose a finite part of an orbit has distinct states,
with minimum $m$ at time zero after relabeling. Among the available
starts take $a$ consecutive positions before the minimum, the minimum
itself and $b$ consecutive positions after it. If

$$
 2^a m < m+2^L,\qquad
 3^b(m+1)<2^b(m+1+2^L),
$$

then all $a+b+1$ factors are different. Their letters can extend past
the interval of starts. In fact any starts with distinct states in the
same interval of $2^L$ consecutive integers have distinct factors.

For the proof, agreement for $L$ steps forces the state difference
to be divisible by $2^L$. Indeed if there are $h$ common odd inputs
then $2^L$ times the final difference equals $3^h$ times the initial
one. For the left side use $v\le2T(v)$ at each step toward the
minimum. On the right use $T(v)+1\le(3/2)(v+1)$. The indicated
states therefore lie in $[m,m+2^L)$.

## Two-sided complexity on a cycle

Let the positive integer orbit have **least** period $N$ and let $p(L)$
be its number of distinct cyclic factors of length $L\ge1$. Write

$$
 R_-=\log_2(1+2^L/m),\qquad R_+=\log_2(1+2^L/(m+1)).
$$

Applying the local lemma on both sides, taking at most one period of
starts, gives

$$
 p(L)\ \ge
 \min\left(N,\ \lceil R_-\rceil+\lceil R_+/\lambda\rceil-1\right).
 \tag{1}
$$

In particular $p(L)=N$ as soon as
$L\ge(\lambda/\kappa)N+\log_2(m+1)$. The coefficient is
$0.3690702\ldots$.

There is a refinement when $p(L)<N$. Some state is then at least
$m+2^L$. Let $a,b$ be the distances to the nearest such state
backward and forward from $m$. Count $h$ odd inputs on the $a$ steps
ending at $m$ and $e$ even inputs on the $b$ steps starting at $m$.
Then

$$
 p(L)+1\ \ge\ a+b
 \ge R_-+\frac{R_+}{\lambda}
 +\kappa h+\frac{\log_2(3(m+1)/(m+2))}{\lambda}\,e .
 \tag{2}
$$

The $a+b-1$ interior states are distinct and below the threshold,
even if the two boundary positions coincide modulo $N$. For the
backward arc the affine formula gives $3^h(m+2^L)\le2^a m$.
On the forward arc each even input $v\ge m$ has shifted multiplier
$(v+2)/(2v+2)\le(m+2)/(2m+2)$. Every odd input has shifted multiplier
$3/2$. Multiplying and taking logarithms gives (2). More generally
each position whose forward arc to $m$ has length $t$ and odd
count $r$ with $t-\kappa r<R_-$ lies below the threshold. All
these positions in one period give distinct factors.

## A stronger threshold for disjoint copies

Suppose the same length-$L$ factor occurs on $k\ge2$ pairwise disjoint
cyclic intervals of inputs. Then

$$
 \boxed{\displaystyle
 (1+(k-1)\lambda)L <
 \lambda\left(1-\frac{\lambda}{k\kappa}\right)N+\log_2(m+1).}
 \tag{3}
$$

For two disjoint copies this gives
$L<0.300964\,N+\log_2(m+1)/\kappa$. Thus between the two
thresholds, repeated factors have to overlap.

**Proof.** Write $O$ for the odd count of the period and $h$ for
the odd count of the common factor. Of the $k$ copies, compare each
with the one of smallest starting value. All other copies stay strictly
above that copy at every matching position, since each branch of $T$
is strictly increasing on its domain. None of the $k-1$ larger copies
contains the cycle minimum.

Proceed forward from $m$ to the start of the first of those larger
copies. That start is at least $m+2^L$ by binary divisibility.
The path to it used at most $O-(k-1)h$ odd inputs because the
$k-1$ larger copies still lie ahead within this traversal. Their
disjointness is needed here. Since even inputs decrease and odd
inputs multiply the shifted value by $3/2$,

$$
 L-\log_2(m+1)<R_+\le\lambda(O-(k-1)h).
$$

The $k$ copies also use $k(L-h)\le N-O$ even inputs. Substitute
$h\ge L-(N-O)/k$ into the preceding inequality and use $O<N/\kappa$,
which follows from multiplying the step ratios on a positive cycle.
This proves (3).

## Two overlapping copies

Let $d$ be the shorter cyclic distance between two starts and take
$L+d\le N$, automatic for $L\le N/2$. Put $c=\lceil L/d\rceil$.
Then

$$
 L<\frac{\lambda}{\kappa}
 \left(1-\frac{\lambda}{\kappa(c+1)}\right)N
 +\frac{\log_2(m+1)}{\kappa}.
 \tag{4}
$$

For $d\ge L$ this is (3) with $k=2$. For $d<L$ label the copies in
the direction in which the second starts $d$ steps after the first.
Their union has period $d$, and the first $d$ letters contain at
least $(L-h)/c$ even inputs because $c$ repeats cover a copy. Those
first $d$ letters and the entire second copy are disjoint. Hence
$N-O\ge(1+1/c)(L-h)$. Also $R_+\le\lambda(O-h)$ as before, since
the larger copy avoids $m$ even in the presence of overlap. Substitution
gives (4). For example $d\ge L/2$ gives
$L<0.323666\,N+\log_2(m+1)/\kappa$.

## Scale and verification

The bounds so far are elementary and use the actual $m$. To express
them in $N$ alone, the [external logarithm estimate and its source
qualification](../landing-dynamics-2026-12-12/CYCLES.md) give

$$
 N^{-13.3}\le N\ln2-O\ln3
  =\sum_{v\ \mathrm{odd}}\ln(1+1/(3v))\le N/(3m).
$$

With that input (1) implies
$p(L)\ge\min(N,(\kappa/\lambda)L-O(\log N))$, with slope
$2.709511\ldots$, and the additive term in (3) is $O(\log N)$.
By (4), on any sequence of such cycles with $N\to\infty$, a pair
of matching factors with $L/N\to\lambda/\kappa$ would have to
satisfy $d=o(N)$.
The estimate places no upper bound on the period and says nothing
about eventual descent of a nonperiodic orbit.

[TwoSided.lean](../../lean/Collatz/TwoSided.lean) verifies binary
divisibility, interval injectivity, both elementary growth bounds and
the local lemma. It also proves the order and odd growth inequalities
used to charge a disjoint copy. The cyclic counts and logarithmic
rearrangements are written arguments.
