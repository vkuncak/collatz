# General-cutoff envelope: independent checker scope

This component checks the root researcher's proposed general-D
first-block theorem. It does not replace the complete ordinary proof.
It preserves the original carry coefficients, static-barrier partition,
bounded-anchor weights and absence of a guard at the final cut plus one.

For `D>=7`, initial slack `delta>D`, and a complete first stop before
the exposed cut, the proposed envelope is

\[
\Delta e\le\lambda d+\rho_D(\mathcal V-\delta)
 +\frac{\mathcal W_{\le D}}{311040}
 +\max\{f_p/9+c_D,\ f_pA_\delta+c_D\delta\},
\]

where `lambda=211/19440`,

\[
\rho_D=\frac{869/9720+1/(3\,2^{D+1})}{D},\quad
c_D=\rho_D-\lambda,\qquad
A_\ell=\frac{2^{1-\ell}}3\bigl(1-(2/3)^\ell\bigr).
\]

The finite checks independently verify both branches, the phase-dependent
tie, exact first-block attainment of each branch, the inherited per-block
prices, and the remaining variation credit. The first-branch selection
for every `D>=9` follows mathematically from `c_D<0` and
`A_delta<A_1` when `delta>D`; the controls sample that conclusion and
retain a negative control for the false general assertion that the
delta endpoint always dominates.

The exact phase identity is

\[
\mathcal V-\delta=(\kappa-1)d+\theta_p-\theta_q.
\]

The convex chord inequality `2^(-theta)<=1-theta/2` on `[0,1]`
and `rho_D<=1/18` give
`rho_D*theta+2^(-theta)/9<=1/9`. The driver checks the endpoint
constants and tests rational phases using certified rational logarithm
intervals. No floating-point logarithm is used. Dropping the nonpositive
`-rho_D*theta_q` gives, for `D>=9`,

\[
\Delta e\le[\lambda+\rho_D(\kappa-1)]d
 +\frac{\mathcal W_{\le D}}{311040}+\frac19+c_D.
\]

At D=9 the proposed constants are

\[
\rho_9=\frac{111637}{11197440},\quad
\frac34\left(\lambda+\rho_9\frac{24}{41}\right)
 =\frac{319261}{25505280},\quad
\frac19+c_9=\frac{1234261}{11197440}.
\]

The conditional target `W_(<=9)<=2100m`, or sufficiently `48B_(<=9)<=m`,
then leaves lower-minus-upper gap

\[
\frac{166643}{15940800000}m
 -\frac{48184418389}{6998400000},
\]

positive first at integer `m=658614`. These targets remain unproved
for the prescribed source, and applying the strict-loss lower bound
requires all inherited actual feasibility, critical-total and future
central-endpoint hypotheses.

Only the base source is materialized. Ten selected guarded cuts from
54 through 215 test the new cutoff-dependent ledger; its full declared
q=263 is not guarded and is not asserted to be. Other profiles are
positive formal words with the original relative phase carried through
every transition. They are not actual nonbase source trajectories.
The internal word envelope at D=9 has 130 words, and the guarded crossing
still has at most seven values, giving 910 complete candidate words.

The checker is a focused new suite. It does not execute the frozen
first-block, bounded-entry, or historical suites. No source occupation
theorem, Lean replay, or external peer review is claimed.
