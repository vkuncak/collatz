# Sources and attribution boundaries

## Period doubling

Narad Rampersad and Manon Stipulanti, *The Formal Inverse of the
Period-Doubling Sequence*, arXiv:1807.11899:

<https://arxiv.org/pdf/1807.11899>

The introduction explicitly defines its period-doubling sequence by
`d_n=v_2(n+1) mod 2`, which is the zero-starting convention used here.
The paper studies formal inverses over finite fields. We do **not**
transfer its finite-characteristic algebraicity results to rational
2-adic values.

Robbert J. Fokkink, Cor Kraaikamp, and Jeffrey Shallit, *Hankel
Matrices for the Period-Doubling Sequence*, arXiv:1511.06569;
published in *Indagationes Mathematicae* 28 (2017), 108--119:

<https://arxiv.org/pdf/1511.06569>

<https://doi.org/10.1016/j.indag.2016.11.008>

Its introductory convention is the complementary one-starting
sequence, and it explicitly also discusses the zero-starting
complement. It provides primary background on Hankel determinants
and rational-approximation questions for this control. None of its
Hankel determinant or real irrationality-exponent results is assumed
in the present proofs.

Vladimír Špitalský, *Recurrence Quantification Analysis of the
Period-Doubling Sequence*, arXiv:1807.09096, introduction:

<https://arxiv.org/pdf/1807.09096>

This gives both the valuation and `0->01,1->00` substitution
descriptions in the zero-starting convention. Again, the elementary
identities used in our argument are proved directly in `RESULTS.md`.

## What is derived here

The `k`-symbol valuation control, its primitivity and precise
periodic-prefix agreement, the general rational-periodic
approximation criterion, its application to arbitrary injective
uniform parity codings, and the finite shift/prefix height bound
are established explicitly in the accompanying note. No historical
priority claim is made for these general approximation principles.

The common-affine-multiplier functional equations are independently
derived from the control recurrence. The final theorem is stronger
than that special case: equal odd counts are not required, because
periodic rational approximants can be formed from complete parity
words while retaining their ordered offsets.

The sole inherited Collatz-family input is the exact checkpoint
formula in
`../../actual_parity/forward_bounds/FORWARD_BOUNDS.md`. The finite
parity-cylinder construction is included in the new proof itself.
There is no dependency on a generic assertion that nonperiodic
automatic Collatz words have irrational seeds.
