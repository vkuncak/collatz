# External theorem and dependency audit

## Original p-adic logarithmic-form input

Kunrui Yu, *Linear forms in p-adic logarithms III*, Compositio
Mathematica 91 (1994), 241--276, printed pp.241--242:

<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>

The original PDF was reopened for this continuation, and the rendered
pages 241--242 were checked directly. The precise introductory bound used is

\[
\Xi<\Phi\log(dB),\qquad
\Phi=22000\left(\frac{9.5(n+1)d}{\sqrt{\log p}}\right)^{2(n+1)}
(p^f-1)\prod_{j=1}^n h_j\log(10ndh').
\]

Here `n` denotes the number of logarithms in Yu, not the exponent
called `n=L+2` in `RESULTS.md`. In our application Yu has `n=2`,
prime `p=2`, and `d=e=f=1`. His exponent parameter is
`B=max(|b_1|,|b_2|,3)`.

The chosen heights are ordered and satisfy

\[
h_j\ge\max\left(h(\alpha_j),
    \frac{|\operatorname{Log}\alpha_j|}{10d},\log p\right),
\]

where the complex logarithm is principal. The default
`h'=max(h_n,1)` can be replaced by `max(h_(n-1),1)` if the last
exponent has minimal p-adic valuation. Our last exponent is one,
so this refinement is valid for all values of the other exponent.

The introductory statement allows the prime two. It does not require
multiplicative independence, nor additional congruences on the bases.
The powered product minus one must be nonzero. `RESULTS.md` treats
that condition explicitly, including the genuine failure at an affine
fixed point of a contracting word. Rational signs do not cause a
problem: both bases are nonzero dyadic units and the principal complex
logarithm condition is checked with an additional `pi` bound.

The exact integer majorant is

\[
K_0=22000\cdot41^6\cdot8=836018346416000,
\quad20K_0=16720366928320000<2\cdot10^{16}.
\]

The earlier start-only proof is
`../../actual_parity/forward_bounds/PUMPS.md`. The current result
changes the starting prefix, admits both signs of the word multiplier,
and supplies the nonvanishing condition needed for that extension.

## Internal dependencies

`../../actual_parity/forward_bounds/FORWARD_BOUNDS.md` establishes
the canonical checkpoint and its forced prefix. It also proves that
a first coefficient crossing with at most `4L` odd steps is already
an actual descent for the relevant residual indices, using exact
checks for `r=2,3`, a separate explicit descent for `r=1`, and a
polynomial exceptional-size bound for `r>=4`.

The exceptional-size theorem and its audited Rhin source are in
`../../arithmetic_rounds/round3/polynomial_thresholds/RESULTS.md`
and `../../arithmetic_rounds/round2/approximation/RHIN_TRANSFER.md`.
The current argument does not change those external hypotheses or
claim an unconditional coefficient crossing.

## What is newly proved here

The exact late-prefix rational target, signed repetition test,
short-word fixed-point exclusion before coefficient crossing,
cumulative bound on repeated-block descriptions, effective
description-based descent condition, and lower bound on the target
height are derived in full in `RESULTS.md`. They are applications
and consequences of the stated external theorem, not assertions
that the remaining Collatz parity-balance problem has been solved.
