# Real and holomorphic extensions: related-work record

Recorded 8 December 2026 in response to the user's proposal to interpolate
the odd and even shortcut branches with trigonometric weights. This note
preserves the subsequent complex-dynamics discussion for integration into
related work. It does not add a proof of integer convergence or residual
descent.

Throughout, the shortcut map is

\[
T(n)=\begin{cases}n/2,&n\text{ even},\\(3n+1)/2,&n\text{ odd}.
\end{cases}
\]

## 1. Sources and precisely attributed results

1. Marc Chamberland, *A Continuous Extension of the 3x+1 Problem to the
   Real Line*, Dynamics of Continuous, Discrete and Impulsive Systems 2
   (1996), 495-509.
   [Author PDF](https://chamberland.math.grinnell.edu/papers/3x_1996.pdf).
   The paper studies the cosine interpolation below. Theorem 3.2 identifies
   two attracting cycles within its specified invariant interval, not all
   of the positive line. Theorem 3.3 shows that every positive integer cycle
   is attracting. The paper also establishes divergent real trajectories.
   Locations: author PDF pp. 8-10 and Theorem 4.4, pp. 13-14.
2. Simon Letherman, Dierk Schleicher, and Reg Wood, *The 3n+1-Problem and
   Holomorphic Dynamics*, Experimental Mathematics 8(3) (1999), 241-251.
   [Publisher and abstract](https://www.tandfonline.com/doi/abs/10.1080/10586458.1999.10504402),
   DOI [10.1080/10586458.1999.10504402](https://doi.org/10.1080/10586458.1999.10504402).
   The abstract states that the constructed entire extensions put every
   integer in the Fatou set, exclude integers from Baker domains, and place
   any non-eventually-periodic integer in a wandering domain. This is not
   a theorem excluding all Baker or wandering domains.
3. Dierk Schleicher, *Dynamics of Entire Functions*, in Holomorphic Dynamical
   Systems, Lecture Notes in Mathematics 1998 (2010), 295-339.
   [Author survey](https://www.math.stonybrook.edu/~bishop/classes/math627.S13/DynamicsEntireOverview.pdf),
   DOI [10.1007/978-3-642-13171-4_5](https://doi.org/10.1007/978-3-642-13171-4_5).
   Question 8.12 and Remark 8.13, printed pp. 333-334, give the exact map
   `G` below, state integer Fatou containment for it, and explain why
   excluding real-intersecting wandering domains would exclude divergent
   integer trajectories while leaving possible additional integer cycles.
4. Alexandre Eremenko, *On the iteration of entire functions*, Banach Center
   Publications 23 (1989), 339-345. The author's
   [short statement](https://www.math.purdue.edu/~eremenko/dvi/esc.pdf)
   records that a transcendental entire function has a nonempty escaping
   set and that its boundary is the Julia set.

Access scope: Chamberland's author PDF was inspected in the preceding
discussion. For Letherman-Schleicher-Wood, the original publisher abstract
and Schleicher's explicit author account were checked; the full 1999 paper
was not retrieved. No theorem number or arbitrary-interpolation-parameter
generalization is inferred from the abstract.

## 2. Cosine interpolation and exact integer derivatives

Define

\[
F(z)=\frac z2\cos^2\frac{\pi z}{2}
+\frac{3z+1}{2}\sin^2\frac{\pi z}{2}
=z+\frac14-\left(\frac z2+\frac14\right)\cos\pi z.
\tag{H1}
\]

These are ordinary complex squares, not squared absolute values. The
function is entire, satisfies `F(n)=T(n)`, and respects conjugation:
`F(conj(z))=conj(F(z))`. The half-angle distinguishes integer parity;
`cos(pi*n)^2` alone would not.

Direct differentiation gives

\[
F'(z)=1-\tfrac12\cos\pi z+
\pi\left(\tfrac z2+\tfrac14\right)\sin\pi z,
\qquad
F'(n)=\begin{cases}1/2,&n\text{ even},\\3/2,&n\text{ odd}.
\end{cases}
\tag{H2}
\]

Consequently, for an integer orbit with `o` odd inputs in its first `k`
shortcut steps,

\[
(F^{\circ k})'(n)=3^o/2^k.
\tag{H3}
\]

For `m` odd-to-odd steps with total division exponent `S`, this is
`3^m/2^S`. It is the existing affine coefficient, not an additional
source-dependent inequality.

The exact remainder at an integer is

\[
F(n+u)-F(n)-F'(n)u
=(-1)^n\left(\frac n2+\frac14+\frac u2\right)
(1-\cos\pi u).
\tag{H4}
\]

For small complex `u`, the remainder is `O((1+|n|)|u|^2)`. Thus a local
linearization cannot be used uniformly over a growing integer orbit with
a fixed neighborhood size without a further estimate.

## 3. Attractors: elementary deductions for this particular map

The fixed point `0` has multiplier `1/2`. The integer two-cycle `1 -> 2 -> 1`
has return multiplier `3/4`. Both therefore attract open complex
neighborhoods. Every integer whose trajectory reaches this two-cycle also
has an open complex neighborhood in its basin, by continuity of the finite
prefix iterate.

Every positive integer cycle would be attracting for `F`. For a cycle of
length `k` with `o` odd inputs, its affine return is

\[
n=\frac{3^o}{2^k}n+b,
\]

where `b>0`: a positive cycle must include an odd step. Thus `3^o/2^k<1`.
This observation does not exclude additional positive integer cycles.
For comparison, `-1` is a repelling fixed point of `F`, with multiplier
`3/2`, and therefore belongs to its Julia set. Thus all-integer Fatou
containment, proved for the specified modified map `G` below, actually
fails for `F`.

An exact nonreal family converges to zero. Set

\[
\alpha=\operatorname{arcosh}(2)/\pi.
\]

The factorization

\[
F(z)+\frac14=(z+\tfrac12)(1-\tfrac12\cos\pi z)
\]

implies, for every integer `k`,

\[
F(2k\pm i\alpha)=-\frac14,
\qquad F(-\tfrac14)=-\frac{\sqrt2}{16}.
\tag{H5}
\]

For `0<t<=1/4`,

\[
F(-t)=-\frac t2+(\tfrac12-t)\sin^2(\pi t/2),
\qquad
0<(\tfrac12-t)\sin^2(\pi t/2)
\le\frac{\pi^2t^2}{8}\le\frac{\pi^2t}{32}<\frac t2.
\]

Hence `-t/2<F(-t)<0`, proving convergence to zero. In particular,
arbitrarily large genuinely nonreal inputs converge, so no universal
modulus cutoff is an escape certificate for this map.

## 4. Growth, numerical pictures, and what is not proved by them

For real `y`, direct substitution gives

\[
F(iy)=\frac{1-\cosh\pi y}{4}
+iy(1-\tfrac12\cosh\pi y).
\tag{H6}
\]

This is exponential one-step growth away from the real axis. A 60-digit
evaluation in the preceding discussion gave

\[
F(i)\approx-2.64798831888038-4.79597663776076i,
\]
\[
F^{\circ2}(i)\approx2904696.78664124-3556979.80983755i.
\]

Those two evaluations do not prove that the orbit of `i` escapes forever.
Existence of some escaping orbits instead follows from Eremenko's theorem,
since `F` is transcendental entire. A plot must distinguish an exceeded
numerical cutoff from a proved escaping orbit. An attracting basin lies in
the Fatou set, but escaping-set membership and Julia-set membership are
different classifications.

## 5. The modified holomorphic extension and the exact conditional bridge

The specific map in Schleicher's Question 8.12 is

\[
G(z)=F(z)+\frac{(\tfrac12-\cos\pi z)\sin\pi z}{\pi}.
\tag{H7}
\]

The extra term is zero at each integer. Its derivative there is
`(1/2)(-1)^n-1`, which cancels (H2). Thus

\[
G(n)=T(n),\qquad G'(n)=0.
\tag{H8}
\]

All integer cycles are superattracting for this map. The cited Fatou,
Baker-domain, and wandering-domain results refer to this construction;
they are not inferred for the unmodified `F` from integer interpolation
alone.

A wandering domain is a Fatou component whose successive component images
never repeat. For `G`, the cited results imply

\[
\text{non-eventually-periodic integer orbit}
\Longrightarrow\text{integer in a wandering domain}.
\tag{H9}
\]

An integer orbit with infinitely many distinct states leaves every finite
set, so its modulus tends to infinity. A theorem excluding wandering
domains containing positive integers would therefore eliminate divergent
positive integer orbits. It would not by itself exclude additional positive
cycles. The cited sources do not prove the required exclusion.

## 6. Dependence on the extension

For any entire `H`, `F(z)+sin(pi*z)H(z)` agrees with Collatz on integers.
In particular, put

\[
H_\lambda(z)=\frac{(\lambda-1)\cos\pi z+1/2}{\pi}.
\]

Its modified interpolation has derivative `lambda` at every integer:

\[
\left(F+\sin(\pi z)H_\lambda\right)'(n)=\lambda.
\tag{H10}
\]

Taking `lambda=0` recovers (H7); taking `lambda=2` makes every integer
cycle repelling without changing any integer trajectory. Even fixing the
integer derivatives leaves freedom to add `sin(pi*z)^2 H(z)`.

Thus stability properties are properties of a specified interpolation.
They are not determined by the integer values alone.

## 7. Relation to the current project

- Equation (H3) recovers the report's affine multiplier. It supplies no
  new bound on the ordered offset, source cylinder, terminal carry, or
  original descent target.
- Rational periodic points of the parity-defined map on odd-denominator
  rationals need not be periodic points of `F` or `G`. The review's main
  README proves why no continuous real interpolation can agree with that
  rational extension everywhere.
- For either `F` or `G`, Collatz is exactly the claim that every positive
  integer lies in the basin of `1 <-> 2`: convergence of an integer orbit
  to that discrete cycle forces eventual equality with a cycle point.
- The wandering-domain implication is a genuine complex analytic
  reformulation of divergence. It is recorded as related work, not as
  a resolution of the project's finite source-conditioned carry problem.

The definitions, algebraic deductions, and example (H5) above have been
written out to make the scope independently checkable. No literature
priority is claimed for these calculations.
