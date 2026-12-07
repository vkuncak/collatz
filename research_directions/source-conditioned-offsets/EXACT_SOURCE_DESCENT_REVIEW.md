# Independent review: descent for composition-indexed exact sources

**Verdict:** the proposed source-discrepancy corollary is valid. A stronger elementary counting argument is also valid and should be the primary proof: it gives exponentially small failure probability and does not require Fourier decay or source-size equidistribution.

Reviewed the complete mathematical statements and proofs in `../strategy/EXACT_SOURCE_DESCENT.md` and `../strategy/exact_source_descent.tex`. Both pass, including the smaller explicit constant used there. The historical references are clearly separated from the self-contained calculation; their metadata and theorem numbering were not separately re-audited in this review.

The statements reviewed here concern a uniform positive composition of total `s` into `n` parts, with `s/n` in a fixed compact interval `K=[mu_-,mu_+]` strictly above `kappa=log_2 3`. Each composition is assigned its least positive odd exact-source representative `R` modulo `P=2^(s+1)`. The endpoint `Y` is a positive odd integer, and the composition is its actual initial Syracuse valuation word from `R`.

## 1. The deterministic implication and its constants

Put `lambda=3^n/2^s`. The affine identity is

\[
 Y=\lambda R+F_n.
\]

Every positive composition satisfies

\[
 0<F_n\le\sum_{j=1}^n\frac{3^{n-j}}{2^{n-j+1}}
       =(3/2)^n-1.
\]

This follows term by term from positive valuations; it makes no stochastic assumption. Let

\[
 \eta=\mu_--\kappa>0,\qquad q=2^{-\eta}<1.
\]

Then `lambda<=q^n<1` for every admissible `n,s`. Non-descent therefore implies

\[
 R\le T_{n,s}:=\frac{(3/2)^n-1}{1-\lambda}.
\tag{1}
\]

The exact normalized threshold is

\[
 L_{n,s}=\frac{T_{n,s}}{2^{s+1}}
 <\frac{\lambda\,2^{-n-1}}{1-\lambda}.
\tag{2}
\]

When `lambda<=1/2`, (2) is at most `2^(-(1+eta)n)`, as proposed. A bound valid for every `n` is

\[
 L_{n,s}\le\frac{1}{2(1-q)}\,2^{-(1+\eta)n}.
\tag{3}
\]

Thus no unexplained finite-size assumption is needed. Constants may become large when the compact interval approaches the critical mean, which is permitted.

## 2. Source-discrepancy proof and interval conventions

Apply unconditional normalized-source discrepancy, or the logarithmic-cylinder unwrapped discrepancy theorem, to the arc `(0,min(1,L_ns)]`. This is a circular interval with the correct endpoint convention for `Y>=R`; no source has normalized coordinate zero. If `L_ns>=1`, the elementary bound one suffices instead. Hence

\[
 \Pr(Y\ge R)\le L_{n,s}+C_{A,K}n^{-A},
\]

with `C_(A,K,D)` after a nonempty logarithmic cylinder filter. Equation (3) absorbs the exponentially small first term into arbitrary polynomial decay. All finitely many smaller `n` are already covered by (3); the source-discrepancy constants can also be enlarged uniformly on nonempty fibers.

The phase correction for conditional source discrepancy must use the unwrapped theorem proved from logarithmic all-conductor cancellation. The weaker wrapped-source theorem for arbitrary partial precision would not justify this ordinary-interval step when `p>0`.

## 3. Stronger proof by injectivity and a binomial mode

The map from compositions to least exact-source representatives is injective: one positive odd source has only one actual initial valuation word of length `n`. Therefore (1) bounds the number of non-descending compositions by the number of positive odd integers below `T_ns`, which is at most

\[
 \frac{T_{n,s}+1}{2}
 =\frac{(3/2)^n-\lambda}{2(1-\lambda)}
 \le \frac{(3/2)^n}{2(1-q)}.
\tag{4}
\]

This estimate is uniform for every admissible finite `n,s`.

For `mu=s/n>1`, the binomial law with `s` trials and success probability `n/s` has its mode at `n`. Its largest mass is at least `1/(s+1)`. Consequently, defining

\[
 \mathfrak h(\mu)=\mu\log\mu-(\mu-1)\log(\mu-1),
\]

one obtains without Stirling asymptotics

\[
 \binom{s-1}{n-1}
 =\frac ns\binom sn
 \ge\frac{e^{n\mathfrak h(\mu)}}{\mu(s+1)}.
\tag{5}
\]

The entropy function is increasing since its derivative is `log(mu/(mu-1))>0`. Moreover `mu_->kappa>3/2`, and

\[
 \mathfrak h(3/2)-\log(3/2)=\tfrac12\log3>0.
\]

Thus `gamma_K=mathfrak h(mu_-)-log(3/2)>0`, and (4)--(5) prove

\[
 \Pr(Y\ge R)\le C_K n e^{-\gamma_K n}.
\tag{6}
\]

For example the explicit constant
`C_K=mu_+(mu_++1)/(2(1-q))` is sufficient, agreeing with the reviewed draft. This is stronger than the superpolynomial discrepancy deduction and is independent of the analytic Fourier estimates.

## 4. After partial source conditioning

Write `H=h-1`. The exact cylinder lower bound in the logarithmic-precision proof gives

\[
 \Pr(E_h(z))\ge c_{\mathrm{cyl},K}^{H}
 \qquad(H\le\delta_0 n),
\]

where `delta_0=min(1,mu_--1)/2` and `c_cyl,K=delta_0/mu_+`. Dividing the nonnegative count bound (6), rather than an oscillating average, is legitimate. Thus

\[
 \Pr(Y\ge R\mid E_h(z))
 \le C_K n\,e^{-\gamma_K n}c_{\mathrm{cyl},K}^{-H}.
\tag{7}
\]

For `H<=D log(n+1)` this is an exponential times a fixed polynomial. It gives arbitrary polynomial decay, uniformly over all nonempty source cylinders; finite exceptions to `H<=delta_0 n` are absorbed into the constant. It also yields exponential decay for some sufficiently small fixed linear source precision, whenever `H<=delta n` and `delta log(1/c_cyl,K)<gamma_K`.

This use of a conditioning probability is legitimate because the numerator is a probability/count. It requires none of the pair-erasure machinery needed for conditional Fourier cancellation.

## 5. Scope that must remain explicit

- The valuation total is already prescribed in a fixed supercritical range. The result does not prove that the actual word from a specified source has such a total.
- Sources are sampled through uniform compositions and their least exact representatives. This is not an assertion about arbitrary deterministic sources, nor a new generic-density theorem for all positive integers.
- After a partial source filter the ensemble still contains many source representatives. Fully specifying one integer can select an exceptional composition; the counting estimate does not rule that out.
- The original source-discrepancy deduction is correct, but presenting it as the essential mechanism would obscure the stronger direct counting proof.

No repository files were modified in this review.
