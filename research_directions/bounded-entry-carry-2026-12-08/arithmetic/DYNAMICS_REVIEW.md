# Independent review of short-cluster grammar and capacity

Date: 8 December 2026. Reviewer: arithmetic recovery task.
Result: **passed**, with no mathematical correction required.
The [review record](dynamics_review.json) binds the exact six reviewed
source, checker, receipt, transcription, and input files.

## Ordinary proof

The next-anchor identity is correct: completeness gives a positive
overshoot, so a t-visit block has next slack at most ceil(t*kappa)-1.
For t<=4 the resulting bounds are 1,3,4,6. Applying the bounded-entry
vocabulary only after the first block of a consecutive guarded short
cluster preserves the initially unbounded entry case.

The internal total is bounded by the entry slack before the static
crossing. Positivity and at most three internal transitions give internal
slack at most eight. The full-total and crossing bounds correctly require
the following guard. A complete final crossing at q+1 can lack this
guard; both the proof and transcription retain that exception.

The word-envelope necessity is immediate from the internal stopping
condition and final guard. For sufficiency, the proposed choice
`x=min(6,V-1)` satisfies `s<=x<V`, and an intercept attaining the
t-step barrier ceiling realizes the required positive overshoot while
all proper-prefix totals stay at most x. The exact free-phase counts
8,39,95,155 sum to 297. I recomputed the composition sums separately.
The phase is free only in this formal envelope; actual prescribed-source
realization is not asserted.

The two-sided modulus retains the future terminal-oddness bit. Endpoint
slacks in 0,...,8 imply `v<=ceil(h*kappa)+8`, hence
`M<1024*3^(k+h)`; the empty-future case is handled separately.
For a nonempty cover whose cells are assigned full-strip intervals of
width at least 2^L, each uniform ceiling capacity exceeds the stated
ratio. Comparison with m/29 gives the necessary window scale. The exact
L=163 inequality and monotonicity of 2^L/L establish the short-window
corollary. These are lower estimates on the particular **upper-capacity
expression**, not lower estimates on actual occupancy. Finer locations
or source exclusions change the premises, as the note states.

## Checker, receipt, and transcription

I read the complete verifier. It enumerates words directly from stopping
and guard conditions at a complete set of rational phase cells, then
compares with a separately constructed envelope. Boundary intercepts,
arbitrarily deeper first entries, and an unguarded final crossing are
covered. The finite modulus cases are explicitly formal endpoint data,
not unverified actual source realizations.

The fresh driver reran successfully with its **41,676-assertion receipt
byte-identical**. Category totals and all five receipt source bindings
match. This rerun is not counted a second time. The TeX fragment retains
the same proofs, guards, exact counts, and restricted capacity scope.
Visual inspection of the future compiled pages is a separate task and
is not claimed here.

No historical suite, nonbase full trajectory, Lean replay, new external
input, or external peer review is asserted.
