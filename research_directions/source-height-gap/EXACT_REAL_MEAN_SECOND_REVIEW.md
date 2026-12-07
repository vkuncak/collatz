# Independent review: exact real first moment

Reviewer: conditional-offsets agent. Date: 2026-12-07.

Reviewed `EXACT_REAL_MEAN.md` and `../../research_report/sections/real_exact_mean.tex` in full. All mathematical statements pass; no correction is needed.

The generating-function identity follows from a finite geometric sum with `U=x/(1-x)` and `V=x/(2-x)`. Extracting coefficients with the waiting-time identity gives both boundary correction terms and the stated exact difference of binomial tails. The formula also specializes correctly at one letter.

At total `2n`, binomial symmetry gives the exact central-binomial expression. The induction lower bound on the central binomial coefficient yields the strict `sqrt(n)` upper bound, while the elementary exponential bound on the `3/4` lower tail makes its Stirling correction negligible. The square-root coefficient and the constant term `-1` are correct.

For compact mean intervals below two, the two upper tails approach one and zero exponentially, and Stirling gives the displayed prefactor and positive exponent. For compact intervals above two, backward binomial ratios are uniformly bounded below one. Their geometric sum gives `mu/[2(mu-2)]`, and the final `-1/2` correction yields `1/(mu-2)` without assuming uniform integrability.

In the critical window `(s-2n)/sqrt(n) -> a`, the entropy exponent has second derivative `1/2` at mean two, so the prefactor divided by `sqrt(n)` tends to `sqrt(pi)*exp(a^2/4)`. The standardized half-binomial threshold tends to `-a/sqrt(2)`; hence its upper tail tends to `Phi(a/sqrt(2))`. Their difference gives exactly `sqrt(pi)*exp(a^2/4)*Phi(-a/sqrt(2))`. The local Stirling and Chebyshev argument stated in the fragment suffices for this convergence claim.

The improved finite resonance bound uses the conditional mean only, with the translation removed in magnitude; it does not confuse a real dyadic exponential with a modular character. The polynomial moment recurrence follows directly by appending the last valuation and correctly includes the `r=0` composition-count case. All conclusions remain ensemble statements.
