# Independent review of the conductor extension and boundary obstructions

Reviewed 2026-12-07 by the source-arithmetic assistant component.
Files reviewed: `DEEP_CONDUCTORS.md` and
`../../research_report/sections/deep_conductors.tex`.
No repository or reviewed source files were edited. This is internal
cross-review, not external peer review or formal verification.

## Verdict

All four mathematical results pass. One minor boundary convention in the
diagnostic recurrence should be stated explicitly; it does not affect any
theorem or the LaTeX proofs.

## Positive logarithmic extension

The artificial source `2^(d+1)-1` has precisely the required first `d`
valuations equal to one. At retained precision `h=d+1`, the strict cut
has `p=d,c=1`, leaving the exact adjusted law `C_(m,u)`. The padding
translation is

    3^m 2^(-(u+d)) (3^d-2^d),

with no scaling of the suffix offset. The padded mean stays in a fixed
supercritical compact interval for `d=O(log m)`, and the old logarithmic
source theorem therefore applies at the full padded conductor. The finite
small-length exception is correctly absorbed into the constant.

## Bounded conductor loss at every length for means at least two

The compact harmonic premise is used on the correct range `1<=tau<3`
and only finitely many real frequencies. The uniform real-profile error
is consequently adequate. Factoring `ell=3^v ell_0` changes the conductor
to `j=k-v` and leaves primitive frequency `2^u ell_0`; the loss is bounded
by `floor(log_3 L)`. Since the mean is at least two, `j>m` for all
sufficiently large lengths, so this does not contradict the established
low-conductor decay theorem. No numerical compactness constants are
asserted.

## Exact boundary on a positive-density subsequence

For the positive real law, the transform is holomorphic in the upper
half-plane and continuous at its real boundary. Zero values on an open
boundary interval permit Schwarz reflection, then the identity theorem;
the positive value at `i` rules out that possibility. This justifies the
nonzero interval within `(1,3)`.

The rotation step `a/kappa` is irrational. Its interval frequencies
therefore give a positive-density set in the index `N`, with
`m=bN,u=aN`. The phase identity is exact and the frequency is already
primitive. The result makes no claim about arbitrary subsequences of
these lengths, including the lacunary actual residual indices.

## Fejer obstruction in a logarithmic band

The real kernel bound has the correct constant: on
`0<=x<=1/[2(H+1)]`, its numerator is bounded below using the chord
of sine and its denominator above by `pi*x`, giving
`K_H(x)>=4(H+1)/pi^2`.

The finite lower-tail input is applied at
`epsilon=1/[2(H+1)tau]`. For

    sigma=beta/(1-beta), H=ceil(L*tau^sigma), tau<=m^D,

this threshold is at least

    [2(L+2)]^(-1) m^(-D/(1-beta)).

Thus `E=D/(1-beta)+1` gives the required polynomial scale for large
`m`. The exponent `E` is fixed before `L` is chosen from the lower-tail
constant; the choice order is valid. The cancellation
`sigma(1-beta)=beta` makes the kernel expectation at least two for a
fixed sufficiently large `L`.

Twice the sum of its positive-frequency weights is exactly `H`, so some
coefficient has real part, and hence magnitude, at least `1/H`.
The subsequent conductor loss and amplitude are respectively bounded by

    sigma*log_3(tau)+log_3(L+1),
    (L+1)^(-1)*tau^(-sigma).

The displayed lower estimate for `j` ensures `j>m` before the primitive
coefficient is used. All constants are uniform on the stated compact
mean interval and for fixed `D`. The theorem correctly allows a
slightly smaller conductor rather than claiming a primitive witness at
every prescribed `k`.

## Diagnostic recurrence boundary

The normalized recurrence itself follows correctly by separating final
valuation one from final valuation at least two. Its displayed range
includes `v=l`, where the coefficient of `Z_l(v-1)` is zero but that
quantity has not been defined. State that this term is omitted when
`v=l`, or extend the definition by `Z_l(v)=0` for `v<l`. This is a
notation repair in the supplementary diagnostic section only.

The numerical probes are clearly separated from the proofs and correctly
described as floating-point diagnostics with a limited frequency sample.
The remaining fixed-linear-slack regime is identified as open; the
limitation of the old renewal induction is not presented as a disproof.

## Scope

The mean-above-two Fejer result does not directly apply to the deficient
residual total range, whose upper asymptotic mean is `32/17<2`. The
rational-mean subsequence statement does cover means below two, but does
not identify the actual residual source or its total. All exact-cylinder
extensions preserve Fourier magnitude by deterministic translation and
do not restore randomness after the full source has been fixed.
