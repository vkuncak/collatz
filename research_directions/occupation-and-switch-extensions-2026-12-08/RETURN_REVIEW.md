# Independent internal review of the return and sign-change conditions

Date: 8 December 2026.

I reviewed `RETURN_DICTIONARY_AND_SIGN_CHANGES.md` against the prior
occupation criterion, finite-pattern source isometry, and phase-unit
hypotheses. Its written conditional proofs and source-precision accounting
are correct. No mathematical correction was needed.

This is ordinary assistant mathematical review. It does not provide the
missing source-dependent upper bound, an external peer review, or a Lean
verification. The companion `verify_returns.py` owns the exact finite
numeric checks; this review does not claim an additional execution of that
driver.

## Return dictionary and count

At two shallow checkpoints, the original coefficients belong to `(1,16)`.
Their exact quotient is `3^d/2^w`, so `-4<d*kappa-w<4`.
Since `d*kappa` is nonintegral, this yields precisely

\[
\max(d,\lfloor d\kappa\rfloor-3)
\le w\le\lfloor d\kappa\rfloor+4.
\]

For `d<=52`, the largest permitted total is 86. Counting all positive
compositions of totals up to 86 gives the stated upper bound `2^86-1`
on the larger containing set of words. The numerator calculation is
also correct: replacing each interior cumulative sum by its positive-part
maximum gives `B<3^d*2^(w-d)`, and `w-d<=34` gives `B<2^117`.
Expanding and contracting return coefficients have the claimed opposite
center signs.

For `E` ordered visits in a cut of length `D_cut`, the total span of the
`E-1` gaps is at most `D_cut-1`. Every nonshort gap consumes at least
53 odd steps. Hence

\[
G\ge E-1-\left\lfloor\frac{D_{\rm cut}-1}{53}\right\rfloor
\]

is valid, with a harmless negative right side for the empty or one-visit
cases. Substituting the earlier occupation bound gives the exact
constants

\[
\beta=\frac{180677}{9000000}-\frac3{212}
=\frac{2825881}{477000000},\qquad
C=\frac{66073559}{3000000}+1.
\]

## Separation and the number 243

The proposed finite certificate

\[
2^{61K_d+1}<3^{61d}<2^{61(K_d+1)-1}
\]

implies `|d*kappa-w|>1/61` for every integer `w`, after checking the
two nearest integers. The strict distance is the one required by the
sign-run argument. Its 52-step range and the separate failing 53rd
boundary remain explicit in the author’s exact verifier.

During a consecutive run of equal coefficient signs, the logarithm of
the coefficient is monotone, with every selected endpoint in `(0,4)`.
The total absolute logarithmic change is therefore strictly less than
four. Each short gap contributes strictly more than `1/61`; long gaps
of the same sign can only add to that change. There can be at most
**243** short gaps in one sign run: 244 of them would already contribute
strictly more than `244/61=4`.

Consequently `G<=243R` for the number `R` of nonempty sign runs, and
the number of sign changes is `R-1` when return gaps exist. The maximum
with zero correctly covers the empty case. The separate estimate
`P,M>=(G-244)/245` follows from the telescoping total drift in `(-4,4)`;
its rounded and unrounded constants are algebraically consistent.

These signs refer to the coefficient multipliers. They should not be
silently reinterpreted as the signs of changes in the actual integer
states, whose affine offsets are positive. The note uses the coefficient
interpretation throughout.

## Source precision, including all normalization bits

Let `T_i=S_i-51` be the division total from the certified prefix endpoint
to a selected checkpoint. If that entire preceding word and a return
of total `w` are fixed, their concatenation has total `T_i+w`.

The rescaled coordinate `h(j)=(x_j+5)/2` is an isometry in `j`, so the
complete word fixes exactly one class

\[
j\pmod{2^{T_i+w}}.
\]

Returning to `r=4+2^54*j` changes the modulus exponent to

\[
54+T_i+w=54+(S_i-51)+w=S_i+w+3.
\]

This agrees with the independent normalization account: the full word
from `z` needs `S_i+w+1` source bits, the factor `H=2z` costs one
additional bit, and passing from the isometric parameter `u=r/2` to
`r` costs another. The extra terminal oddness bit has not been lost.

At a shallow checkpoint `i>=17`,

\[
T_i\ge\lfloor(L+i+2)\kappa\rfloor-L-61
\ge(L-65)/2.
\]

The last step uses `kappa>3/2` and odd `L`, so that
`3(L+19)/2` is an integer. The stated linear precision cost for this
complete-word congruence is therefore correct. It is not a lower bound
on every possible symbolic proof, and the note explicitly keeps that
distinction.

## Endpoint transfer and remaining obligation

The derived short-return and sign-change bounds are necessary consequences
of the occupation requirement for a feasible actual prefix. A
source-dependent upper bound violating any one of them would therefore
contradict the occupation requirement, force the strict aggregate loss,
and exclude the declared no-suffix central band.

No such upper bound is proved here. A finite return dictionary does not
give fixed-prime smoothness of shifted states, distinct transitions, or
a bounded number of repeated blocks. The count and sign arguments do not
assume distinctness, and do not create a wholly covered orbit segment to
which the existing phase-unit theorem could automatically apply.

The original source, target, critical total, full terminal cell, and
finite horizon are retained in the conditional result. Neither its
ordinary proof nor this review establishes a full residual crossing or
descent theorem.
