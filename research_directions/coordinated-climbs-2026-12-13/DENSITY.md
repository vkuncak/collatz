# Coordinated rises in almost every bit length

Write $\kappa=\log_2 3$. All times count shortcut steps, so an odd
step sends $x$ to $(3x+1)/2$. An input, as distinct from the
output of a step, is counted at its departure time.

**Theorem.** Outside a set of natural density zero of positive integers
$k$, put $n=\lfloor(\log_2 k)/20\rfloor$. For all sufficiently large
such $k$ there are at least $2^{n-7}$ distinct $k$-bit starts $x$ with

$$
 T^{k+3n}(x)>x^\kappa 2^{(2\kappa-3)n}.
$$

Each walk has exactly $n$ isolated falls and $n+1$ rising runs up to
that date. Its $n$ local peaks and its endpoint form a strictly
increasing sequence. In particular the improvement factor is at least
a positive constant times $(\log x)^{(2\kappa-3)/20}$.

The density is over **bit lengths**. We exhibit a sparse collection
within each successful length. The exponent of the logarithm here is
smaller than the one in the [two-climb example](../landing-weights-2026-12-13/PEAKS.md).
The benefit is the abundance of lengths, the multiplicity at each
length and control of many successive climbs. The proof below uses
finite Fourier series. It needs no independence of successive parities.

## 1. A family of actual parity words

For $n\ge1$, put $Q=2^{20n}$. A word consists of $n$ blocks of length
20. In block $j$, counting from zero, prescribe a single even input at
offset $i_j\in\{2,\ldots,17\}$. Use odd inputs everywhere else. In
this proof fix $i_0=2$ and let the other offsets vary independently.
There are $N=16^{n-1}$ words.

For a word define the following residue in $\mathbb Z/Q\mathbb Z$,
where all powers of three in denominators are invertible.

$$
 R=-\sum_{j=0}^{n-1}2^{20j+i_j}3^{-(19j+i_j)}\pmod Q.
$$

A start $u$ follows the word if and only if $u+1\equiv R\bmod Q$.
Indeed in the shifted coordinate $z=u+1$ an odd input changes $z$
to $3z/2$ and an even input to $(z+1)/2$. Clearing the powers of two
and dividing out the total power of three gives the displayed formula.
For sufficiency, the first even position contributes the first nonzero
binary digit to the shifted residue. More generally the first
differing parity position of any two words is the valuation of their
residue difference. The earlier summands cancel, the differing
summand is an odd multiple of the corresponding power of two and all
later ones vanish at that precision. This works for all binary words,
with the exponent of three at an even position given by the number of
earlier odd inputs. The $2^{20n}$ words therefore account for every
residue. This is the usual parity-vector correspondence, in shifted
coordinates.

[Lean](../../lean/Collatz/Coordinated.lean) proves the equivalence
`word_iff` for every list of input parities using the integer numerator
$3^h(u+1)+C$. The recursion for $C$ gives a summand $2^t 3^{h-s}$
for an even input with $s$ previous odd inputs at time $t$.
`correction_append` proves how these corrections combine when lists
are joined. The formula for $R$ above divides through by the unit
$3^h$ and moves the correction to the other side.

Let $S$ be the resulting set of $N$ residues. Every $R\in S$ has
valuation exactly two. A prefix of $d$ binary digits here means the
**low** $d$ digits. Two facts will be used.

* At precision $d\ge1$ at most $16^{\lceil d/20\rceil-1}$ prefixes
  occur, since the first block is fixed.
* At precision $20n-v$, each prefix has at most
  $16^{\lceil v/20\rceil}$ completions. All complete initial blocks
  have been recovered.

For an initial run of $m\ge0$ odd steps choose $x=2^m z-1$.
The shifted value after these steps is $3^m z$. We therefore need
$z=3^{-m}R\bmod Q$ to lie in the short interval

$$
 I=(2^{17n-1},2^{17n}).
$$

Throughout, the representative is in $[0,Q)$. If this happens, $x$ has
exactly $k=m+17n$ bits. The first run has $m+2$ rises. There are at least
four rises between any two falls and at least two after the last fall.
Even two rises after a halving give a factor greater than one.

The endpoint $y$ has $m+19n$ odd inputs in $m+20n$ steps. Discarding
the added ones and using $x<2^{m+17n}$ yields

$$
 \frac{y}{x^\kappa}
 \ge \frac{3^{m+19n}}{2^{m+20n}x^{\kappa-1}}
 >2^{(2\kappa-3)n}.
$$

## 2. The collision estimate

For $1\le D\le Q/2$, count ordered pairs $(j,R)$ with $1\le j\le D$,
$R\in S$ having the same product modulo $Q$. The maximum number
giving any one product is at most $32D^{1/5}$.

**Proof.** When $D\ge Q/4$, for each $R$ there are at most two choices of
$j$, since multiplication by $R$ has period $Q/4$. Now $2N\le32D^{1/5}$.

Otherwise the product is nonzero and determines $v=v_2(j)$. Divide
by $2^{v+2}$. For a fixed odd residue $b$ we need

$$
 l(R/4)\equiv b\pmod {2^{20n-v-2}},
 \qquad j=2^v l,\qquad 1\le l\le D/2^v.
$$

Put $d=\lceil\log_2(D/2^v)\rceil\le20n-v-2$. Knowing $R$ modulo
$2^{d+2}$ fixes $l$ modulo $2^d$ and hence fixes $l$ in range, also
when $d=0$. By the first prefix bound this allows at most
$2^{(d+2)/5}$ choices. With $l$ fixed, its oddness fixes $R$ modulo
$2^{20n-v}$. By the completion bound there are at most $16\,2^{v/5}$
possibilities left. Multiply and use $d+v\le\log_2 D+1$.
This proves the estimate.

## 3. A short interval for most dilations

Put $L=2^{17n-2}$ and $K=Q/L=2^{3n+2}$. On the finite cyclic group
use the triangular function

$$
 f(z)=\frac{Q}{L^2}\#\{0\le a,b<L:z=3L+a-b\bmod Q\}.
$$

It is supported in $I=(2L,4L)$, has mean one and is bounded by $K$.
With $e_Q(u)=\exp(2\pi i u/Q)$ use
$f(z)=\sum_j c_j e_Q(jz)$, taking centered representatives.
For $0<|j|\le Q/2$,

$$
 |c_j|=L^{-2}\left|\sum_{a=0}^{L-1}e_Q(ja)\right|^2
 \le\min(1,(K/(2|j|))^2).
$$

This follows by summing the geometric series and using
$|\sin(\pi j/Q)|\ge 2|j|/Q$.

For a dilation $a$ define $H(a)=N^{-1}\sum_{R\in S}f(aR)$. We first
take the normalized mean square over **all** $Q$ dilations. The
constant term of this Fourier expansion contributes exactly 1.
For any band of positive frequencies $j\le D$ with $|c_j|\le A$,
orthogonality and the collision estimate give

$$
 \left\|N^{-1}\sum_{j\ \mathrm{in\ band}}\sum_{R\in S}
 c_j e_Q(ajR)\right\|_2^2
 \le \frac{A^2}{N^2}ND\,(32D^{1/5}).
$$

Indeed only pairs with equal products survive the average. The same
bound holds on the negative side. Take first $1\le j\le K$ and then
$2^{s-1}K<j\le2^sK$ for $s\ge1$, truncating at $Q/2$. In the latter
band take $A=2^{-2s}$. By the triangle inequality,

$$
 \|H-1\|_2\le
 2\sqrt{32}\frac{K^{3/5}}{\sqrt N}
 \sum_{s\ge0}2^{-7s/5}
 <20\,K^{3/5}/\sqrt N.
$$

Thus at most a fraction $1600 K^{6/5}/N$ of all dilations have
$H(a)<1/2$. Every other dilation puts at least $N/(2K)=2^{n-7}$
residues in $I$. For a unit these give distinct starts.

## 4. Returning to actual initial climbs

The powers $3^{-m}$ run once through a subgroup of size $Q/4$ in
each period of $Q/4$ consecutive exponents. Indeed
$v_2(3^{2^j}-1)=j+2$ for $j\ge1$, by squaring starting at 9.
Restricting the preceding exception bound to this subgroup costs a
factor at most four. In every complete period the fraction of failing
$m$ is therefore at most

$$
 \min(1,6400 K^{6/5}/N)\le \min(1,2^{20-2n/5}).
$$

Here $6400\cdot 2^{12/5+4}<2^{20}$. This is an explicit asymptotic
bound. Its constants are too large for the small examples in the search.

For $Q\le k<2^{20}Q$, put $m=k-17n$. In any initial portion of this
band of length $J$ the number of exceptions is bounded by
$(J+Q/4)\min(1,2^{20-2n/5})$ by covering with whole periods.
Up to any cutoff $X$ these bounds sum to $O(X^{49/50})$, by a
geometric series over the bands, using $2^{-2n/5}=Q^{-1/50}$.
This proves the theorem, including natural density at cutoffs that
are not band endpoints.

## What the average leaves open

The same successful words would give $y^{29}>x^{46}$ if $m\le100n$.
That interval has just $100n+1$ possible exponents, while the period
is $2^{20n-2}$. The exception estimate allows every one of those early
exponents to be bad. A power gain requires information localized at
the beginning of the period. The proof above supplies a quantitative
comparison for such an investigation. It does not put the first
success at a linear distance.
