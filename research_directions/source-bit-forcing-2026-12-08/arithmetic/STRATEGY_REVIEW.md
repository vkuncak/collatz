# Independent arithmetic review of the source-exclusion component

Date: 8 December 2026. Reviewer: the arithmetic/source-inverse component.
The reviewed files and their exact SHA-256 bindings are recorded in
`strategy_review.json`; `verify_strategy_review.py` reproduces the
finite arithmetic controls below.

## Outcome

No mathematical correction is required in the reviewed strategy note.
The ordinary argument excludes the marked formal family's common
initial ramp for every nonbase prescribed parameter. Its inverse-bit
corollary is valid, including the strict precision bound, terminal
oddness and persistence under later extensions. This is a restricted
source exclusion, not the general weighted occupation bound.

The review reads the frozen late-repetition theorem as an inherited
input. It checks that the current application satisfies that theorem's
stated hypotheses and constants. It does not repeat the external audit
of Yu's theorem, constitute external peer review, or claim a Lean
verification.

## Proof checks

1. **Clock and fixed point.** The old canonical tail starts at
   `H=(3^(L+2)+13)/64=2z`, exactly the current clock origin.
   The certified prefix reaches `y_p` at time `1+51=52`.
   Compressed valuation three corresponds to shortcut word `100`,
   of length three and affine fixed point `1/5`. The positive integer
   checkpoint cannot equal that fixed point. Thus the inherited
   late-repetition theorem applies without a new guard assumption.

2. **Run count and extra bit.** The identity
   `5y_k-1=3^k(5y-1)/2^(3k)` makes k complete compressed steps
   equivalent to `v2(5y-1)>=3k+1`. The additional one is necessary
   for an odd endpoint. Substitution of the fixed prefix gives exactly
   the modulus `2^(59+3k)` in the source cofactor test. Its fixed
   cofactor is odd and independent of j.

3. **Uniform excluded ramp.** The inherited bound at time 52 is
   `3k+58<11*10^17*(r+1+ln53)`. Since `ln53<4` and
   `11(r+5)<30(r+1)` for r>=4, it gives
   `k<10^18(r+1)`. The frozen marked-family bound supplies
   `k=a-1>(2*3^r-69)/4`. The explicit base comparison at r=64,
   followed by multiplication by three, makes those inequalities
   incompatible for every nonbase r. The marked-family existence
   thresholds are met by every such r; no assertion is made that
   the base source lies in the family's stated range.

4. **The inverse-bit corollary.** On the common ramp,
   `K=3(a-1)>3*3^r/2-207/4>3^r>=r>bit_length(j)`.
   If the canonical inverse J lies below `2^h` and has the same low
   h bits as j, then J=j. The full-word source dictionary then makes
   the excluded ramp actual. For a positive extension, its inverse
   reduces to the ramp's inverse modulo `2^K`. Hence a nonzero bit
   already forced in that ramp cannot be canceled by a later mark.
   The argument retains the full incoming prefix and does not assume
   independent inverse bits.

5. **Early-entry restriction.** The inequality
   `U_t>L/2+3t/2-5`, together with endpoint slack at most seven,
   gives `3k>L+3a-2v-22`. Combining it with the inherited theorem
   and `ln(v+1)<=ln(L+1)<2(r+1)` yields precisely
   `(6*10^16*(r+1)+1)(v+3)>L+3a-13`.
   Only the stated v<=L assumption is used in the logarithmic bound.

6. **General target quantifiers and final charge.** The note correctly
   distinguishes all actual guarded prefixes through any t<=q from
   those whose guard persists through q. The inverse formulation at
   a first overweight prefix is equivalent to excluding the former
   prefixes, so it cannot be inferred only from a statement restricted
   to full-horizon sources. The exact identity
   `W_(<=7)=C_q+w_tail` uses the unique original final block with
   terminal visit q. It uses no valuation or guard at q+1. Replacing
   the parent's 512m target by the present 1500m target changes only
   the numerical reserve; the prefix-versus-horizon distinction
   remains necessary.

## Independent controls and scope

The review driver reconstructs the complete-word residue for
`P+(3,...,3)` and inverts that residue with the separately checked
source inverse. This is independent of the strategy driver's method,
which solves `5y_p(j)-1=0` one bit at a time. It reproduces all six
reported canonical parameters, checks their full terminal-oddness
congruences, and verifies nested inverse residues. A negative control
flips the highest parameter bit: it preserves the weaker affine
integrality modulus and fails the required terminal-oddness modulus.

It also recomputes the fixed prefix cofactor directly as its defining
sum, checks the actual base normalization and selected integer
comparisons used in the uniform exclusion, and verifies the source
bindings in the strategy receipt. These finite calculations test
identities, normalizations and boundary conventions; the uniform
family exclusion follows from the written proof and its stated
inherited input. No nonbase full source or moving-length trajectory
is materialized.
