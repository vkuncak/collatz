# Forward real convergence and an exact approximation barrier

Status: short deterministic consequence of uniform reciprocal orbit sparsity; the derivation and exact converse passed independent review by the proof-strategy agent. This is not a claimed new convergence theorem and does not resolve the existence of a divergent orbit.

## Existing material and attribution

The frozen report already proves the classical Bernstein inverse series in `research_report/sections/background_dyadic.tex`, equation `bgdyadic:inverse-series`, citing Bernstein and Lagarias (1996). For chronological odd valuations, that is the 2-adic identity used below. Searches and direct reading of the relevant frozen background and approximation sections did not find the additional real convergence, future-minimum rate, or the explicit product-of-errors lower bound below.

Uniform power sparsity of infinite Collatz orbit sets is classical: Garcia and Tal, *A note on the generalized 3n+1 problem*, Acta Arithmetica **90** (1999), 245–250, [DOI 10.4064/aa-90-3-245-250](https://doi.org/10.4064/aa-90-3-245-250), equation (6) and Corollary 1. Their displayed estimate has power times logarithm size strictly below the interval length and therefore implies reciprocal summability. The complete primary article at the URL above was inspected directly. The following real convergence is a direct deduction of this classical input. For an explicit rate, use the independently reviewed elementary estimate in `UNIFORM_ORBIT_SPARSITY.md`.

## 1. The forward correction product

Let `y_0,y_1,...` be an infinite nonrepeating orbit of positive odd integers under the Syracuse map. Write

\[
 a_i=v_2(3y_{i-1}+1),\qquad
 S_n=\sum_{i=1}^n a_i,\qquad S_0=0,
\]
\[
 P_n=\prod_{i=0}^{n-1}\left(1+\frac1{3y_i}\right),\qquad
 Q_n=\sum_{i=1}^n\frac{2^{S_{i-1}}}{3^i}.
\]

Let `B` be the uniform reciprocal-tail constant from the elementary sparsity note. Its relevant assertion is

\[
 \sum_{x\in O,\ x\text{ odd},\ x\ge N}
       \log\left(1+\frac1{3x}\right)\le B N^{-1/40}
 \qquad(N\ge1)
\tag{1}
\]

for a single distinct forward orbit set `O`.

**Proposition.** The limits `P_infinity` and `alpha=Q_infinity` exist in the real numbers, with

\[
 1<P_\infty\le e^B,\qquad
 0<\alpha=y_0(P_\infty-1)<\infty.
\tag{2}
\]

Moreover, exactly at every finite depth,

\[
 \frac{2^{S_n}}{3^n}y_n
   =y_0P_n=y_0+Q_n.
\tag{3}
\]

**Proof.** Multiplying the Syracuse identities gives the first equality in (3); telescoping after multiplying the `i`th recurrence by `2^{S_i}/3^i` gives the second. Distinctness allows (1) to bound the full sum of logarithmic factors by `B`. Thus the increasing product converges, and (3) gives (2).

Distinct positive integer values tend to infinity. Consequently

\[
 \frac{2^{S_n}}{3^n}\longrightarrow0,\qquad
 S_n-\kappa n=\log_2\frac{y_0P_n}{y_n}\longrightarrow-\infty.
\tag{4}
\]

This is a necessary coefficient pattern of a hypothetical nonrepeating positive orbit, not a contradiction. The real product bound has not forced the divisions to cross a descent threshold.

## 2. A rate in the future minimum

Let

\[
 M_n=\min_{i\ge n} y_i.
\]

The minimum exists by well-ordering and tends to infinity because the orbit never repeats. Applying (1) to the future tail gives

\[
 0<\log\frac{P_\infty}{P_n}\le B M_n^{-1/40}.
\tag{5}
\]

In particular,

\[
 0<\alpha-Q_n
   =y_0P_\infty\left(1-\frac{P_n}{P_\infty}\right)
   \le y_0P_\infty B M_n^{-1/40}.
\tag{6}
\]

No rate for the unknown future minimum in terms of `n` is asserted. This restriction matters if the estimate is used in a rational-approximation argument.

## 3. The other completion and the exact converse

Equation (3), together with oddness of `y_n`, gives

\[
 |Q_n+y_0|_2=2^{-S_n}.
\tag{7}
\]

Thus the same rational partial sums tend to the positive real number `alpha` in the ordinary metric and to the negative odd integer `-y_0` in the 2-adic metric. This is compatible with the classical inverse-parity identity; it is not a contradiction between two equalities in a single completion.

There is also an exact reformulation. An infinite nonrepeating positive odd orbit exists if and only if there are positive integers `a_1,a_2,...` such that

1. the 2-adic sum `sum_(i>=1) 2^(S_(i-1))/3^i` is a negative odd integer `-y_0`; and
2. the corresponding real series has a finite sum.

The forward implication is proved above. For the converse, the 2-adic series always converges since `S_i>=i`. Its tail beyond `n` has exact valuation `S_n`: its first term has this valuation, and every later term has strictly larger valuation. Therefore

\[
 y_n=\frac{3^n}{2^{S_n}}(y_0+Q_n)
\]

is an ordinary odd integer. It is positive in the real metric, and the finite identities give

\[
 2^{a_{n+1}}y_{n+1}=3y_n+1.
\]

Hence these are the actual Syracuse valuations of the positive integer `y_0`. If this orbit repeated, its eventual positive cycle would contribute a fixed factor strictly greater than one on every circuit of `P_n`. Then (3) would force `Q_n` to diverge in the real numbers, contrary to the second hypothesis. The orbit is therefore nonrepeating.

This is a reformulation of the divergent-orbit part of Collatz, with periodic obstructions left separate. It supplies no criterion for deciding whether such a code exists.

## 4. Positivity limits a direct approximation argument

The first omitted positive summand gives the exact lower bound

\[
 \alpha-Q_n\ge\frac{2^{S_n}}{3^{n+1}}.
\]

Combining with (7),

\[
 (\alpha-Q_n)|Q_n+y_0|_2\ge3^{-n-1}.
\tag{8}
\]

Writing

\[
 Q_n=\frac{A_n}{3^n},\qquad
 A_n=\sum_{i=1}^n3^{n-i}2^{S_{i-1}},
\]

one has `3` not dividing `A_n`, since its final summand is a power of two and all earlier summands are divisible by three. Thus its reduced denominator is exactly `3^n`. The ordinary rational height `H(Q_n)=max(A_n,3^n)` is comparable to `3^n` because `Q_n` has a fixed finite positive limit. In particular (8) implies

\[
 (\alpha-Q_n)|Q_n+y_0|_2\ge\frac1{3H(Q_n)}.
\tag{9}
\]

No estimate demanding that this particular product of errors beat `H(Q_n)^(-1-epsilon)` can hold eventually. Equivalently, including its exact 3-adic denominator factor gives

\[
 (\alpha-Q_n)|Q_n+y_0|_2|Q_n+y_0|_3\ge\frac13.
\tag{10}
\]

This does not rule out every arithmetic approximation approach. It identifies a concrete limitation of these raw forward partial sums. The real target `alpha` is not known to be algebraic, the future-minimum bound supplies no known approximation exponent in rational height, and positivity already enforces (8). Further progress would need additional arithmetic structure, a different approximant, or an estimate that uses more than this two-completion convergence.

More explicitly, put `q=3^n` and `A=A_n`. For the natural two-variable linear forms at the three relevant places,

\[
 (A-\alpha q,q)\quad\text{at infinity},\qquad
 (A+y_0q,q)\quad\text{at }2,\qquad
 (A,q)\quad\text{at }3,
\]

the product of all six absolute values is exactly

\[
 q(\alpha-Q_n)2^{-S_n}\ge\frac13.
\]

Consequently these particular forms cannot meet a small-product hypothesis even if one separately established that `alpha` is algebraic. This calculation does not assert a limitation on other choices of forms or other approximation sequences.
