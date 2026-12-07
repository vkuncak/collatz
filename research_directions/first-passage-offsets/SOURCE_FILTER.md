# Exact source admissibility inside the fixed-sum offset ensemble

This is an elementary deterministic statement. It identifies precisely where
conditioning on one prescribed source differs from the polynomial-probability
bridge events used in the proposed conditional Fourier argument.

Let `y_0` be a positive odd integer and let `a_1,...,a_n` be a positive
composition of `s`. Put

\[
 S_j=\sum_{i=1}^j a_i,\quad S_0=0,\qquad
 B_j=\sum_{i=1}^j3^{j-i}2^{S_{i-1}},\quad B_0=0.
\]

## Exact source filter

The composition is the first `n` **exact** Syracuse valuations from `y_0`
if and only if

\[
 \boxed{\quad
 B_n\equiv2^s-3^n y_0\pmod {2^{s+1}}.
 \quad} \tag{1}
\]

Equivalently, `v_2(3^n y_0+B_n)=s`.

**Proof.** If the composition is actual, its endpoint is the positive odd
integer `y_n=(3^n y_0+B_n)/2^s`, giving (1).

Conversely assume (1). For `j<n`, positivity of the remaining parts gives
`s>=S_j+1`. Modulo `2^{S_j+1}`, the full numerator reduces to

\[
 3^n y_0+B_n
 \equiv3^{n-j}(3^j y_0+B_j)
       +3^{n-j-1}2^{S_j}.
\]

The term displayed after the parenthesis is the `i=j+1` term of `B_n`;
all later terms are divisible by `2^{S_j+1}`. The full numerator is also
divisible by that modulus. Dividing its congruence by the odd number
`3^{n-j-1}` therefore gives

\[
 3(3^j y_0+B_j)+2^{S_j}\equiv0\pmod {2^{S_j+1}}.
\]

Since any odd multiple of `2^{S_j}` is congruent to `2^{S_j}` modulo
`2^{S_j+1}`, this proves

\[
 v_2(3^j y_0+B_j)=S_j.
\]

The terminal case is the hypothesis. Hence every
`y_j=(3^j y_0+B_j)/2^{S_j}` is a positive odd integer. The identity
`B_j=3B_{j-1}+2^{S_{j-1}}` now gives

\[
 3y_{j-1}+1=2^{a_j}y_j,
\]

so each `a_j` is exactly the required valuation.

The extra bit in the modulus is essential. For example, the candidate
`y_0=1,n=1,a_1=1` has an integral endpoint `2`, but its actual Syracuse
valuation is `2`. A congruence modulo `2^s` would accept this false candidate;
(1) correctly rejects it.

## Probability and conditional mixing

For a fixed `y_0,n,s`, at most one composition passes (1), by uniqueness of
the actual trajectory. In the uniform positive-composition ensemble its
probability is therefore either zero or exactly

\[
 \binom{s-1}{n-1}^{-1}. \tag{2}
\]

When `s/n` stays in a fixed compact subset of `(1,infinity)`, this probability,
when nonzero, is exponentially small in `n`. For `s=mu n+O(1)`, its logarithm
is `-n h(mu)+O(log n)`, where

\[
 h(\mu)=\mu\log\mu-(\mu-1)\log(\mu-1)>0.
\]

The exact source event is consequently outside the polynomial-cost
conditioning furnished by the cyclic bridge. More strongly, once conditioned
on source admissibility, the whole composition and its offset
`F_n=2^{-s}B_n mod3^n` are deterministic. Every Fourier coefficient of this
conditional point mass has magnitude one.

This does not make a source-specific bad-event estimate impossible. It rules
out the claim that the distribution of one exact source can itself inherit
mixing from the ambient composition ensemble. The desired transfer must
control the relevant bad event or its majorant, using additional arithmetic.

## The residual source in the same congruence

For `H=(3^{L+2}+c)/64`, let `b=v_2(H)` and `y_0=H/2^b`. Multiplying (1) by
`2^{b+6}` gives the equivalent source-specific filter

\[
 \boxed{\quad
 2^{b+6}B_n
 \equiv2^{s+b+6}-3^{L+2+n}-c3^n
 \pmod {2^{s+b+7}}.
 \quad} \tag{3}
\]

The equivalence uses the exact value of `b`, so `y_0` is integral and odd.
This exhibits the prescribed-source information in the same ordered offset
used by the random affine method. It does not prove that the actual sum `s`
lies in a favorable mean range.
