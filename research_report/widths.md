# Widths supporting a fixed parity word

[Chapter 61](../lean/book/Chapter61.html) ·
[Guide](../guide/widths.md) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#40-widths-of-a-given-word) ·
[Lean dependencies](../lean/width_verification.txt)

## Testing one bit at every rotation

Use $W_{b+1}(x)=T(x)\bmod 2^b$ with the exact shortcut $T$.
Say the width admits a nonempty word $u$ if there is a
return after its $p$ letters with those input parities.
This includes repetitions of shorter words. The lap may
go through 0 or 1, in which case the actual program stops.

Write $P=3^h$, $Q=2^p$, where $h$ counts ones. Compute the
ordinary [affine correction](machine_words.md) $c$ by starting
at zero and, at odd positions $i$ counting from zero, updating
$c$ to $3c+2^i$. Here “odd” means that letter $i$ is one.
Repeat with every cyclic shift. For each $c$, the rational
$c/(Q-P)$ has an odd denominator. Its low $w$ bits are the
unique $0\le x<2^w$ with $(Q-P)x\equiv c\bmod 2^w$.

**Theorem.** Width $b+1$ admits $u$ precisely when bit $b$ is
zero for **every** one of the $p$ rationals. The cycle with
this specified starting phase is unique when it exists.

**Necessity.** Each lap input is in the lower half. Starting
the lap at this input, ordinary affine iteration with the
wrap losses left in gives $Qx+2^{b+1}m=Px+c$. Thus the
input is the unique low representative of the rational and
must pass the test. See [WidthCongruence](../lean/Collatz/WidthCongruence.lean).

**Sufficiency.** For the first letter $e$ and the next
rotation's correction $c'$, expansion gives
$2c'=3^ec+e(Q-P)$. The candidate $x$ has parity $e$
by reduction modulo 2. Consequently
$$
     2((P-Q)T(x)+c')=3^e((P-Q)x+c).
$$
Divide out one factor of two. The next candidate and $T(x)$
agree modulo $2^b$. Since the next candidate also fits in
the lower half, it is exactly $W_{b+1}(x)$. Do this around
the lap. See [WidthStep](../lean/Collatz/WidthStep.lean) and
[WidthLaps](../lean/Collatz/WidthLaps.lean).

## Periodicity in the width

Put $d=|P-Q|$. For $P>Q$ compute bit $b$ of $-c/d$ by
starting at $c$, applying
$$
                  R_d(q)=\frac{q+d(q\bmod2)}2
$$
$b$ times and taking the parity. If $z$ is the solution of
$dz+c\equiv0\bmod 2^b$ in $[0,2^b)$, then
$R_d^b(c)=(dz+c)/2^b$. Indeed each successive bit is the
parity of the current quotient, by oddness of $d$.
[WidthDigits](../lean/Collatz/WidthDigits.lean) proves this
calculation. For $P<Q$, use the same recurrence on $c+d$
and **reverse** the required bit. The complement of
$-(c+d)/d$ is $c/d$ at every precision.

**Theorem.** For $2^b\ge3^p$ any $n>0$ with
$2^n\equiv1\bmod d$ is a period of admission as the width
varies. In particular one exists with $n\le d$.

For an initial quotient $v$ between 1 and $2^b$,
$R_d^b(v)$ is between 1 and $d$ and its product with $2^b$
equals $v$ modulo $d$. The same holds at $b+n$ with the
same residue. These representatives must coincide. Zero
stays zero. The estimate $c+2^p\le3^p$ follows by induction
on the word, so this covers both possible initial quotients.
Pigeonhole on $2^0,\ldots,2^d$ modulo $d$ gives the required
$n$ by cancellation. See [WidthPeriod](../lean/Collatz/WidthPeriod.lean)
and [WidthTable](../lean/Collatz/WidthTable.lean).

A computation over successive widths can keep $p$ quotients,
each bounded by $\max(v,d)$ for its initial $v$. One may
instead process the rotations sequentially at a given width.
The period bound may be large and this method still requires
a choice of word. It gives no cutoff in $p$.

## The word with six odd inputs

For $u=1111110$ we have $d=601$ and
$$
           (c_0,\ldots,c_6)=(665,697,745,817,925,1087,1330).
$$
Since $2^{25}=601\cdot55831+1$, the test repeats every
25 positions from $b=12$ on. A kernel check for $1\le b<37$
accepts just $12$ and $25$. Hence the complete answer is
$$
 w\ge2,\qquad w\bmod25\in\{1,13\}.
$$
The initial widths are $13,26,38,51,63,76,\ldots$.
Two initial odd inputs force a start above 2. After hitting
0 or 1 the machine cannot return above 2, so the lap avoids
both exits. The word has just one even position, making
seven the least period. [WidthSeven](../lean/Collatz/WidthSeven.lean)
proves the width classification and nontermination. This
completes the [earlier sufficient construction](machine_words.md#a-family-of-seven-step-loops).
Other words can have cycles at other widths.

## One family of exact starts

For $k\ge1$ set
$$
 x_k=64\frac{2^{25k}-1}{601}-1,\qquad N=25k+6 .
$$
Then $601x_k+665=2^N$. Write $x_i'=T^i(x_k)$ and repeat
the seven corrections periodically as $c_i$. As long as
$i<N$, divisibility of $601x_i'+c_i$ by $2^{N-i}$ forces
the next input parity and
$$
 2(601x_{i+1}'+c_{i+1})=3^{x_i'\bmod2}(601x_i'+c_i).
$$
Inductively the divisibility persists with one fewer bit
per step. This gives two consequences on the **same exact
trajectory**.

1. For every $i\le N$ the odd count is $i-\lfloor i/7\rfloor$,
   whence $128^i(T^i(x_k))^7\ge729^i x_k^7$.
2. For $0<b<N-t$ and $t\ge6$, bit $b$ stays zero from
   time zero through time $t$ exactly if $b\bmod25$ is
   0 or 12. In fact each observed bit is determined by
   the corresponding fraction, and the first seven values
   already have every phase. For $t<6$ the sufficient
   direction remains true.

Given a finite collection of these positions and any duration,
increase $k$ so the largest position plus the duration is
less than $N$. The statements hold simultaneously. In
particular the positions $12,25,37,50,62$ in the first 64
bits can all stay zero with arbitrarily large relative gain.
See [WidthExact](../lean/Collatz/WidthExact.lean) and
[WidthMany](../lean/Collatz/WidthMany.lean).

## The relation between two widths

**Theorem.** Take an actual lap at width $B+1$. Its word
is admitted at width $b+1$, $b<B$, exactly when every
state of the original lap has bit $b$ clear. This follows
from uniqueness of the congruence solution at each
rotation. Reducing the larger states gives all the smaller
candidates.

If the word expands, $P>Q$, the larger lap must wrap.
Without a wrap it would be a true exact lap, contradicting
the multiplier inequality. The [two-bit theorem](two_missing.md)
then forces $B-b\ge12$. The seven-step pattern attains
equality at 26 and 38 bits. In
[WidthCompare](../lean/Collatz/WidthCompare.lean) only the
separation result needs the compiled check of Chapter 60.

## Comparison with rational cycle results

The periodic rational and its uniqueness are classical.
See [Lagarias (1990), Theorem 2.1](https://doi.org/10.4064/aa-56-1-33-53)
and the [earlier affine formulas](../lean/book/related-work.html#lit-cycles).
The correspondence between the periodic point and a
modular graph path is also explicit in
[Nashida, Lemma 2.4](https://doi.org/10.5281/zenodo.23081448).
Eventual periodicity of the digits of an odd-denominator
rational is elementary. The point here is the lower-half
test for **this** unsigned program, the complete width
calculation for a particular lap, the simultaneous exact
growth construction and the spacing bound. We did not
find those specific quantitative conclusions stated in
the sources examined.
