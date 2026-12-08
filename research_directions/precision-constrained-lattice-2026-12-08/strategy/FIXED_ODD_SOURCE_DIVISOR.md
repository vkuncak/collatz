# Disposition of a fixed odd source-divisor route

Date: 8 December 2026. Research note only; no occupation bound is claimed.

The prescribed exponent supplies an ordinary odd-divisibility condition
in addition to the inherited dyadic isometry. Its transport is exact,
but its fixed modulus is too small to give the required occupation
bound by a capacity count in a full height strip. This conclusion is
restricted to that counting route. Narrow endpoint intervals and
growing or combined moduli are not excluded.

## 1. Exact common divisor and prefix transport

Retain the actual source

\[
r_j=4+2^{54}j,\quad j\ge0,\quad L_j=2\cdot3^{r_j}+1,
\quad z_j=(3^{L_j+2}+13)/128.
\]

Put

\[
A=3^{2^{54}},\quad C=3^{162},\quad
T=C^{A-1},\quad D=(z_1-z_0)/2^{52}.
\]

Then `L_j=162 A^j+1` and `z_j=(27 C^(A^j)+13)/128`.
The integer D is positive and odd. More explicitly,

\[
D=\frac{3^{165}(T-1)}{2^{59}},\qquad v_3(D)=165.       \tag{1}
\]

Indeed `v_2(A-1)=56`, `v_2(C-1)=3`, and elementary lifting for
the base C gives `v_2(T-1)=59`. Also `3` does not divide `T-1`.
These are the same elementary lifting identities used in the frozen
`source-bit-forcing-2026-12-08/arithmetic/SOURCE_CURVATURE_AND_EXACT_LIFTS.md`.

For j>=1, let `h_j=(A^j-1)/(A-1)`. The finite geometric identity gives

\[
\boxed{
z_j-z_0=2^{52}D\sum_{t=0}^{h_j-1}T^t.
}                                                       \tag{2}
\]

Thus every prescribed source is congruent to z_0 modulo D. For any
fixed complete positive word W of length a, total S and ordered
numerator B(W), an actual endpoint Y from z_j satisfies

\[
2^S Y=3^a z_j+B(W),
\]

and hence

\[
\boxed{
Y\equiv2^{-S}\bigl(3^a z_0+B(W)\bigr)\pmod D.
}                                                       \tag{3}
\]

Only two is inverted here, so the factor `3^165` in D causes no
problem. Inverting three modulo D would be invalid. Nor can D be
multiplied independently by an inherited past-word modulus `3^k`:
those moduli share a factor, and compatible congruences combine with
their least common multiple. The residue in (3) depends on the whole
word W, not just on the incoming slack or the charged word type.

## 2. Quantitative limitation at the moving height scale

For all j>=2,

\[
\boxed{D<2^{2L_1},\qquad L_j>4L_1,\qquad
        \frac{2^{L_j}}D>L_j^2+1.}                     \tag{4}
\]

The first inequality follows from `D<z_1<4^(L_1)`; the latter
comparison follows directly from
`3^(L_1+2)+13<128*4^(L_1)`. For the second, `A>=9` and

\[
L_j\ge162A^2+1>4(162A+1)=4L_1.
\]

Since L_j is odd, these comparisons give

\[
\frac{2^{L_j}}D>2^{L_j-2L_1}
\ge2^{(L_j+1)/2}>L_j^2+1.
\]

The last elementary inequality holds for every odd L>=163. It holds
at 163, and passage from L to L+2 doubles the left side, while
`2*(L^2+1)-((L+2)^2+1)=L^2-4L-3>0`.

Every open interval of width V contains at least `ceil(V/D)-1`
integers in any fixed residue class modulo D. Consequently, when
`V>=2^(L_j)` and j>=2, **every** class in (3) has more than `L_j^2`
integer representatives in that interval. The common shallow-state
strips in
`research_directions/changing-slack-renewals-2026-12-08/arithmetic/SOURCE_WINDOWS_AND_RENEWAL_CAPACITY.md`,
Section 3, equation (3), have at least that width: their width at a
nonnegative level h is `(2^(h+1)-1)*2^L+2^(h+1)*E_*`, with `E_*>0`.
Merely adjoining this fixed source modulus therefore leaves
more than quadratically many generic integer representatives, whereas
the desired occupation budget is only linear in L_j.

This is a statement about the size of a residue-class relaxation. It
does not assert that those representatives are actual source states,
share a word, or satisfy the endpoint contract. It shows why the
capacity of the full relaxed strip does not itself yield the desired
linear upper bound. The word-dependent residue cannot be treated as
one common class for all times without a separate argument.

## 3. What this disposition does not rule out

The conclusion in Section 2 assumes an interval of width at least
`2^(L_j)`. It does not apply automatically to the much narrower
critical endpoint intervals, whose width can be on the scale of L_j.
The fixed D is enormous, and for an extensive finite parameter range
it can exceed such a narrow interval's width. No uniform exclusion of
those endpoint cells has been proved here. Even at j=1, where (4) is
not asserted, a strong single-cell restriction would still require a
bound on how many relevant word-dependent cells occur.

There are also larger source divisors on more restrictive parameter
families, including divisors depending on j. Their heights, common
factors and dependence on the word must be tracked afresh. This note
does not prove that every use of odd source information fails.

The exact ternary fact `v_3(2^(L_j)-2)=r_j+1` was also considered.
It is already present in the project's Mersenne-prefix arithmetic and
is not a new restriction from this continuation. Neither that fact nor
(2) currently supplies an implication from heavy cutoff-nine charge to
a small-height arithmetic certificate.

All claims above follow from the displayed finite identities and
integer inequalities. No full nonbase source was materialized, no new
external theorem was invoked, and no source occupation estimate or
Collatz conclusion is asserted.
