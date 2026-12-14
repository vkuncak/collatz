# 2. The Christoffel maximum and what it says about integer cycles

Carlos Fernández and Santiago Ibáñez, [*Christoffel Words as Extremal Structures in Collatz Dynamics*](https://arxiv.org/abs/2607.24844v1),
24 July 2026. The page and equation numbers below refer to [v1](https://arxiv.org/pdf/2607.24844v1).

**Assessment.** The maximum in Theorem 7.3 is correct. Lorenz Halbeisen
and Norbert Hungerbühler already determined it in 1997, including the
word that attains it. Their proof explains an inference missing on
p. 12 of v1. The distinction that matters for a cycle search is between
maximizing a rational minimum and making that minimum an integer.

**Follow-up in this project.** The [core formalization](../../lean/Collatz/GridCut.lean)
now proves the upper-bound direction on integer orbits. The proof
uses the paper's argument directly. We also [vary the place of the cut](../landing-period-2026-12-13/FREQUENCY.md)
according to a height attached to each value. This gives a bound
on the number of different odd values below a chosen threshold.

## The direct reference

Lorenz Halbeisen and Norbert Hungerbühler,
[*Optimal bounds for the length of rational Collatz cycles*](https://doi.org/10.4064/aa-78-3-227-239),
*Acta Arithmetica* **78** (1997), no. 3, 227–239
([journal PDF](https://www.impan.pl/shop/publication/transaction/download/product/109514?download.pdf),
[author copy](https://people.math.ethz.ch/~halorenz/publications/pdf/collatz.pdf)).
The match is exact, down to the order of maximization and minimization.

| Fernández and Ibáñez | Halbeisen and Hungerbühler |
|---|---|
| Length $N$, weight $r$, word $d$ | $\ell,n,s$ |
| Offset $C(d)$ in (4) | $\varphi(s)$ in §2, pp. 228–229 |
| Fixed point (3) | Lemma 2, credited there to Lagarias |
| $\max_d C_{\min}(d)$ | $M_{\ell,n}$ defined on p. 229 immediately after Lemma 2 |
| Upper Christoffel word in (6) | Ceiling differences $\tilde s_i$ in Lemma 5 |
| Theorem 7.3 | [Lemmas 4–5 and Corollary 1, pp. 230–231](https://www.impan.pl/shop/publication/transaction/download/product/109514?download.pdf#page=4) |
| Length-only bound, Corollary 8.3 | Stronger estimates in §4, especially (11) and the next display |

Lemma 5 gives both the value and attainment. Uniqueness up to rotation
follows from the strict comparison in Lemma 4. The 1997 paper works
with rationals of odd denominator. Its optimization is over **all**
binary words of prescribed length and weight, the same finite set as
in Theorem 7.3. I found no citation of that paper in v1.

For a Lean reference, [Eric Merle's archived sources](https://doi.org/10.5281/zenodo.24052983)
include the statement of Lemma 5 in `hh1997/Labo/HH1997_Enonces.lean`
and `lemma4_thm` and `lemma5_thm` in `HH1997_Preuves.lean`. These are
useful starting points for formalization. We inspected the source
without rebuilding it or importing it into this project.

The word terminology also has a history here. Josefina López and Peter
Stoll, [*The 3x+1 Conjugacy Map over a Sturmian Word* (2009), pp. 150–151](https://math.colgate.edu/~integers/j13/j13.pdf#page=10),
Definition 10 and Lemmas 11 and 14, describe the upper Christoffel
period, the positions of its ones and its rational cycle value.
Their [2021 preprint, pp. 35–36](https://arxiv.org/pdf/2101.12747v1#page=35)
explicitly uses Halbeisen and Hungerbühler's result on the minimum.
Fernández and Ibáñez discuss [Kevin Knight's work on high cycles](https://doi.org/10.1016/j.disc.2025.114812)
on pp. 16–17. That exclusion of nontrivial integer high cycles matters
for the arithmetic question below.

## From a word to a rational cycle

Use the shortcut map $T(x)=x/2$ on even inputs and $(3x+1)/2$ on odd
inputs. Write $d_0,\ldots,d_{N-1}$ for the input parities, with ones at
zero-based positions $p_0<\cdots<p_{r-1}$. Put

$$
C(d)=\sum_{j=0}^{r-1}2^{p_j}3^{r-1-j},\qquad
D=2^N-3^r,\qquad C_{\min}(d)=\min_{0\le a<N} C(\tau^a d),
$$

where $\tau$ rotates one place to the left. Composition along the word
gives $2^NT^N(x)=3^rx+C(d)$. A cycle would require $x=C(d)/D$.
For $r>0$ positivity requires $D>0$. The zero word gives zero.

Every word really does give the indicated rational periodic point.
See [Lagarias (1990), Theorem 2.1 and (2.1)](https://www.impan.pl/shop/publication/transaction/download/product/106574?download.pdf#page=3).
The denominator $D$ is odd, $C(d)\equiv d_0\bmod2$, and

$$
2C(\tau d)=3^{d_0}C(d)+d_0D.
$$

Thus the next state has exactly the rotated numerator, with parity
defined by the numerator over an odd denominator. The least period
may divide $N$. For a positive integer cycle one also needs $D\mid C(d)$.
If this holds, the entire cycle is integral since the successive parities
are correct. Its minimum is $C_{\min}(d)/D$.

For instance, at $(N,r)=(5,3)$ take $w=11010$. Here $D=5$ and
$C(w)=9+6+8=23$. The cycle in order has numerators
$23,37,58,29,46$ over 5. Its minimum $23/5$ maximizes the rational
minimum. It fails the divisibility test.

## A short proof of Theorem 7.3

Here is the prefix argument of Halbeisen and Hungerbühler in the
notation of the 2026 paper. For $1\le r\le N$, let $w$ have prefix
counts $\lceil kr/N\rceil$ at every length $k$. Its ones occur at
$p_j=\lfloor jN/r\rfloor$. This convention includes powers of a shorter
Christoffel word when $\gcd(N,r)>1$. Define

$$
U(N,r)=C(w)=\sum_{j=0}^{r-1}2^{\lfloor jN/r\rfloor}3^{r-1-j}.
$$

**Upper bound.** Periodically extend an arbitrary word $d$ and write
$S_k$ for its prefix counts. Cut where the periodic quantity
$S_k-kr/N$ is smallest. The new prefix counts are at least
$\lceil kr/N\rceil$ at every length. Hence every one is at least as
early as its counterpart in $w$. The offset is at most $U(N,r)$,
strictly smaller if even one position differs. This bounds the minimum
over rotations and also proves uniqueness if the bound is attained.

**Attainment.** A rotation of $w$ starting at position $a$ has prefix
counts

$$
\left\lceil\frac{(a+k)r}{N}\right\rceil-
\left\lceil\frac{ar}{N}\right\rceil
\le \left\lceil\frac{kr}{N}\right\rceil .
$$

Now every one occurs at least as late as in $w$, so each rotated offset
is at least $U(N,r)$. This proves $C_{\min}(w)=U(N,r)$. The case
$r=0$ has just the zero word.

The second comparison is essential. On p. 12 the proposed sequence
of swaps from the chosen representative of $w$ to $w$ is empty.
That observation alone gives no comparison with the other rotations.

## Which estimates survive the audit?

* **The linear statistic on pp. 7–8.** A rotation minimizing the sum
  of positions of the ones need not minimize $C$. For `1110000100`
  the one-based position sum is 14, uniquely minimal over the rotations,
  and $C=185$. The rotation `1001110000` has sum 16 and $C=179$.
  The upper-bound argument only needs one rotation whose offset is small.
* **Proposition 7.1.** For $r\ge1$ the valid statement is
  $U(N,r)\le U(N+1,r)<2U(N,r)$. Each position advances by at most one
  and the first position stays fixed. If $r\mid N$ none moves, as in
  `1010` and `10100`, both of offset 7. Otherwise the last position
  advances because it equals $N-\lceil N/r\rceil$. This proves the
  exact equality condition. Corollary 7.2 still follows for $D>0$
  since the denominator more than doubles.
* **Theorems 8.1 and 8.2.** For positive integer cycles these follow
  directly by multiplying $T(y)/y$ over the cycle. With minimum $m$,

$$
2^N=\prod_{y\ {\rm odd}}(3+1/y)\le(3+1/m)^r\le4^r .
$$

Thus $m\le(2^{N/r}-3)^{-1}$, and $N=2r$ forces the trivial cycle.
The closed endpoint on p. 17 needs this qualification. The word
`10` gives precisely $1\leftrightarrow2$.

* **Corollary 8.3.** For $N\ge2$ set $r_0=\lfloor N\log_3 2\rfloor$.
  The reciprocal $(2^{N/r}-3)^{-1}$ **increases** with admissible $r$.
  The maximizing endpoint in v1 is correct despite the reversed sign
  in the proof. At $N=1$ the formula would divide by $r_0=0$.
* **The discussion on p. 16.** Strict suboptimality gives no quantitative
  separation from the maximum. Irrational limiting density alone also
  gives no Sturmian conclusion. Duplicate each letter of a binary
  sequence of irrational density strictly between 0 and 1. The density
  is unchanged and both `00` and `11` occur arbitrarily late, violating
  balance at length two. A claim specific to actual positive trajectories
  would require additional dynamics.

## What is lost by dropping the floors?

For a fixed length the sharp word bound is

$$
m\le\frac{U(N,r)}{2^N-3^r}
\le\frac{U(N,r_0)}{2^N-3^{r_0}}.
$$

The second inequality uses Halbeisen and Hungerbühler, Lemma 7.
One can also pair summand $j$ at weight $r$ with summand $j+1$ at
weight $r+1$. The exponent of 3 stays fixed and the exponent of 2
does not decrease, with an extra positive term left over.

In the [proof of their Theorem 3, (11) and the next display](https://www.impan.pl/shop/publication/transaction/download/product/109514?download.pdf#page=10),
Halbeisen and Hungerbühler already give the factor **0.9** in place of
1 in the length-only bound for $N>160$. For the last row of Table 1
in the 2026 preprint, $N=485$ and $r_0=306$, the elementary bound is
about $99\,780.79$, while the exact floor sum gives $72\,058.07$.

There is a simple way to see the asymptotic size of the improvement.
This calculation, the [second maximum](02-second.md) and the
[integer cycle analysis](02-cycle-words.md) are deductions for these notes. No priority claim is intended.
Put $\alpha=N/r$, $\kappa=\log_2 3$ and $q=2^\alpha/3>1$.
The ratio of the exact bound to the elementary one is

$$
\frac{U(N,r)}{2^N-3^r}(2^\alpha-3)
=\frac{\sum_{j=0}^{r-1}q^j2^{-\{j\alpha\}}}
       {\sum_{j=0}^{r-1}q^j},
$$

where braces denote fractional part. Along **any** sequence with
$\alpha\to\kappa$ from above this tends to $1/(2\ln2)\approx0.72135$.
Indeed the weighted average of $e^{2\pi i h j\alpha}$ for any fixed
nonzero integer $h$ is

$$
\frac{q-1}{q e^{2\pi i h\alpha}-1}\longrightarrow0 .
$$

The geometric sums simplify because $r\alpha=N$ is integral. The
limiting denominator is nonzero since $\kappa$ is irrational. The
Fourier criterion for equidistribution therefore gives the uniform
measure on the circle. The one discontinuity of $2^{-\{x\}}$ has
measure zero, so the limit is $\int_0^1 2^{-x}\,dx$ as claimed.

This constant improves a bound on the smallest state. The separate
question of how far an **integer** cycle must be from the maximizing
word leads to a [quantitative separation bound](02-cycle-words.md).
