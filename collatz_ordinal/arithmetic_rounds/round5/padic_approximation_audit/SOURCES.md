# Primary sources and the precise transfer audit

## Verified Yu specialization

Kunrui Yu, *Linear forms in p-adic logarithms III*, Compositio
Mathematica 91 (1994), 241--276:

<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>

Printed pp.241--242 were independently read as rendered page images.
The introduction states `Xi < Phi log(dB)` with

\[
\Phi=22000\left(\frac{9.5(n+1)d}{\sqrt{\log p}}\right)^{2(n+1)}
(p^f-1)\prod h_j\log(10ndh').
\]

The required heights, their ordering, and the last-exponent-unit
refinement of `h'` agree with the corrected Round 3 and Round 4
notes. In those rational specializations `d=1`, so `log(dB)=log B`.
The safe majorant `22000*29^6*32=418755617984000<10^15` is valid.
No multiplicative-independence assumption is needed for this
introductory statement. Its nonzero-product assumption is satisfied
because the relevant powered product is negative.

## Additive logarithm forms: a precise failed admissibility test

Neea Palojärvi and Louna Seppälä, *A p-adic lower bound for a linear
form in logarithms*, arXiv:2107.00971v2 (18 May 2022):

<https://arxiv.org/html/2107.00971v2>

Section 2 defines forms `lambda_0+sum lambda_i log_p(1+alpha_i)`.
Theorem 2.1 requires

\[
f=\tfrac12 3^{-m}e^{-1.03883m}Q^{-m}M^{-m}
\alpha^{-m-1}>1,
\]

where `M=max |alpha_i|`, `alpha=max |alpha_i|_p`, and `Q alpha_i`
are integers. Theorem 2.8, for `M<1`, requires the stronger
`log f>=1`.

Our substitution `m=1`, `alpha_1=3`, `M=3`, `Q=1`,
`alpha=1/3` gives exactly `f=exp(-1.03883)/2<1`.
The inverse encoding `alpha_1=-3/4`, `M=3/4`, `Q=4` has the
same `QM=3` and the same failed test. Thus neither stated theorem
applies by these substitutions. No claim is made about every possible
transformation or refinement of its proof.

## A group-theoretic bound does not silently add a constant term

Clemens Fuchs and Duc Hiep Pham, *Commutative algebraic groups and
p-adic linear forms*, Acta Arithmetica 169 (2015), 115--147;
author version arXiv:1404.4209v2:

<https://arxiv.org/pdf/1404.4209>

Theorem 2.1 requires the group `G` to be disjoint from the additive
group, as well as a semistability condition. Appending `G_a` to
`G_m` to represent a rational constant does not satisfy the former
hypothesis: the diagonal inside its two additive coordinates is not
a product subgroup. This theorem is therefore not used for our
inhomogeneous boundary expression. No general statement about all
other algebraic-group lower bounds is inferred.

## Located but not used as a theorem

Ari Heimonen, Tapani Matala-aho, and Keijo Väänänen,
*On irrationality measures of the values of Gauss hypergeometric
function*, Manuscripta Mathematica 81 (1993), 183--202:

<https://doi.org/10.1007/BF02567853>

The publisher's accessible page states that logarithmic cases are
included, but the full paper was not accessible in this audit. Its
unread hypotheses and numerical strength are not assumed.

The exact boundary and gap proofs in `RESULTS.md` use only the
earlier proved inverse classification, convergent power-series
identities, and elementary valuations. They do not depend on an
unverified external irrationality measure.
