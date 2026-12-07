# Independent review of exact real first moments

Reviewed 2026-12-07 by the source-arithmetic assistant component.
Source reviewed: `EXACT_REAL_MEAN.md`.
This is internal mathematical cross-review, not external peer review or
formal verification. No repository or source-draft file was edited.

## Verdict

The derivation passes. No mathematical correction is required.

## Checks

1. **Generating function.** The finite geometric sum of
   `3^(j-1) V(x)^j U(x)^(n-j)` has exactly the stated rational form.
   It reduces to `V(x)` when `n=1`. The apparent pole at `x=1/2`
   causes no difficulty for formal coefficient extraction.

2. **Coefficient identity.** Convolution with `(1-x)/(1-2x)` gives
   the waiting-time binomial tails with parameters `1/2` and `3/4`.
   The last coefficient has half its full weight restored separately,
   producing exactly `C/2` and `lambda*C/2`. Thus the correction
   `(lambda-1)/2` is correct.

3. **Critical mean.** At `s=2n`, the identity
   `P(Bin(2n,1/2)>=n)=(1+c_n/4^n)/2` gives formula (4), including
   the constant `-1`. The central-binomial induction has the correct
   inequality direction. Dropping the nonnegative lower-tail term gives
   the strict upper bound `E F_n < sqrt(n)`. The stated Chernoff choice
   bounds the `3/4` lower tail by `(3/4)^n`, and Stirling then gives
   the stated `sqrt(pi*n)/2 - 1 + O(n^(-1/2))` expansion.

4. **Below two.** On a compact interval inside `(log_2(3),2)`, the
   `3/4` upper tail tends uniformly to one and the `1/2` upper tail
   tends uniformly to zero, exponentially. The Stirling prefactor is
   `sqrt(pi*n*mu*(mu-1)/2)` and the exponential rate is
   `mu*log(2)-H(mu)`, positive away from two.

5. **Above two.** The scaled `1/2` lower-tail sum has final summand
   ratio `binom(s,n-1)/C=s/(s-n+1)`. Its backward ratios tend to
   `1/(mu-1)` and have a compact-uniform geometric majorant. The sum
   therefore tends to `mu/[2(mu-2)]`. The scaled `3/4` lower-tail
   sum is `O_K(lambda)` by the additional factor `3^j`, with backward
   ratios bounded by `1/[3(mu_- -1)]`. Combining the correction
   `-1/2` yields `1/(mu-2)`, uniformly on the stated compact sets.

6. **Central window.** For `(s-2n)/sqrt(n)->a`, the rate expansion is
   `n[mu*log(2)-H(mu)]->a^2/4`. The `1/2` upper-tail limit is
   `Phi(a/sqrt(2))`; subtracting it gives the stated
   `sqrt(pi)*exp(a^2/4)*Phi(-a/sqrt(2))` coefficient. The weak central
   limit argument described is sufficient; no rate is asserted.

7. **Finite resonance.** The substitution `(m,u)=(3q,6q)` and the
   elementary first-moment bound give exactly
   `1-2*pi*sqrt(3q)*(64/81)^q`. The `q=60` certificate uses valid
   inequalities `pi<4`, `sqrt(180)<14`, and the stated integer-power
   comparison. The cylinder parameters `(240,480,121,180,360)`
   are consistent with the established exact suffix law.

8. **Polynomial moments.** Appending the last part gives
   `F_n=(3F_(n-1)+1)/2^a`. Binomial expansion and the series
   `sum_(a>=1)(x/2^r)^a=x/(2^r-x)` prove the triangular recurrence,
   with the stated base cases. Its zeroth and first moments agree
   with the preceding formulas.

## Optional wording refinement

In the proof above mean two, the phrase describing the `3/4` tail's
"analogous last-term ratio" would be clearer as "scaled final summand."
That quantity is `O_K(lambda)`; the immediately following backward ratio
is a different object. The argument itself is correct.

## Scope

All conclusions concern the fixed-total composition ensemble or its
previously established exact conditional suffix law. The draft correctly
does not infer a property of the actual word of a prescribed integer,
large-real-frequency decay, or a polynomial ranking function.

## LaTeX transcription follow-up

The integration fragment `../../research_report/sections/real_exact_mean.tex` was also checked.
Its formulas, constants, asymptotic regimes, and polynomial recurrence
match the reviewed derivation. The only correction reported was a
reference type: the frozen label `sourcecyl:finite-counterexample`
belongs to an Example, so its citation in the finite-resonance proof
should say `Example`, rather than `Proposition`, unless that environment
is deliberately changed during integration.
