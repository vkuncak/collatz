# Independent arithmetic and conditioning review

Reviewer: source-arithmetic assistant component. Scope: ordinary mathematical
cross-review, not external peer review or formal verification. No repository
files were edited during this review.

## Exact partial-source conditioning

Reviewed `partial-conditioning/PARTIAL_SOURCE_CONDITIONING.md`.

The proof passes, including:

- the strict cut `T_p<h`, the censored part and all empty-fiber cases;
- the exact adjusted total `u=s-h+1` and the binomial probability ratio;
- the deterministic offset translation, including its 3-adic valuation
  when the censoring length is even;
- the positive rational restart and its ordinary-integrality criterion;
- applying existing Fourier estimates directly to the identified conditional
  suffix law, without dividing by a rare-event probability;
- the linearly many prescribed bits corollary and adjusted-mean range;
- the uniform fractional-moment proof and the exact mean-two high-conductor
  counterexample.

One wording correction was made by the author after review: following a
deterministic modular translation, the **magnitude** of the coefficient tends
to one; its phase need not do so.

## Logarithmic source precision

Reviewed `partial-conditioning/LOGARITHMIC_SOURCE_PRECISION.md` and
`logarithmic_source_precision.tex`.

The proof passes, including:

- the factorial identity for the source-cylinder mass and its uniform
  `c_K^(h-1)` lower bound;
- defining the prefix event on the independent geometric space separately
  from the fixed-total residue formula;
- conditioning on outside letters, suffix pair totals, and an unpaired final
  suffix letter;
- revealing only the pairs touched by the source event, and leaving the
  remaining splits independent and uniform;
- the bound of at most `H/2+1` deleted damping factors, also for odd suffix
  length;
- the fixed damping parameter, independently of the requested polynomial
  decay exponent, as specified in the frozen uniform-renewal proof;
- division by the joint-event probability only after obtaining a new
  nonnegative majorant;
- all conductors: the large-conductor polynomial-loss argument and the
  small-conductor exact suffix argument;
- uniform handling of the finitely many small lengths on nonempty fibers;
- the unwrapped source-circle consequence. Factoring the deterministic real
  phase involving `Delta` avoids any need to bound `Delta` itself; the
  adjusted suffix moment controls the remaining phase error.

No mathematical correction was required.

## Real-size equidistribution of exact source representatives

Reviewed `strategy/REAL_SOURCE_EQUIDISTRIBUTION.md`.

The proof passes, including:

- the exact source/terminal-oddness identity and CRT Fourier phase;
- the conductor `m-v_3(t)` for potentially nonprimitive integer frequencies;
- the cutoff below `3^(m/2)` and absorption of the real fractional-moment error;
- the elementary positive Fejer-kernel discrepancy argument, including its
  constants, circular complements and boundary atoms;
- the polynomial cutoff and choice of a larger Fourier exponent;
- exact wrapped-source translation with the **modular** inverse of three;
- the ordinary-interval upper bound obtained from the wrapped image;
- the distinction between wrapped and unwrapped equidistribution;
- the additive-discrepancy limitation for one prescribed source atom.

The translation constant must be a residue modulo a power of two. Replacing
it by ordinary real division by three can introduce an erroneous one-third
phase when the censoring length is even. The reviewed draft already uses
the correct modular constant, so no correction was required.

## Status of the reviewer's real profile

The companion `REAL_RESONANCE_PROFILE.md` received independent review by the
conditional-offsets assistant. That review passed the finite-sampling prefix
coupling, uniform tail argument, `O(log^2(m)/m)` characteristic profile,
non-atomicity, exact moment criterion and residual-source phase cancellation.

The results reviewed here remain ensemble estimates. None establishes that
the single composition selected by all bits of a residual integer has a
favorable valuation total or proves residual descent.
