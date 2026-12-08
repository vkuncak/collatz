# Independent internal review of interrupted envelopes

Date: 8 December 2026.
Reviewed note: [INTERRUPTED_ENVELOPES.md](../INTERRUPTED_ENVELOPES.md).
Reviewer: a separate assistant agent from the note's author.

## Outcome

The exact endpoint maximum, explicit restart cost, central-band exclusion,
and linear restart budget are correct under the stated contract. The
new interval exclusions together with the initial exclusions give strictly
more formal coverage and retain every trailing completion. The actual
trajectory's membership in an excluded
family remains open. This is an internal mathematical review, not external
peer review, formal verification, or a replay of historical suites.

## Independent derivation

The cap on `(a,a+2q]` has first value `U_a+1`, then strictly increasing
steps of one or two. Its value at each position is at most the barrier
because `ceil(3h/2)-1<=floor(3h/2)<=U_{a+h}-U_a`. It therefore joins
every possible preceding cumulative sum at `a`. The following free barrier
or next adjacent interval's first cap is strictly larger than the last
cap. This proves that all coordinates can attain their individual maxima
simultaneously. It covers an interval beginning at the fixed prefix and
adjacent intervals sharing a boundary. The terminal total is unaffected
because every controlled index is at most `n-1`.

The normalized ordered-numerator contribution on one interval equals

\[
f_a\sum_{h=1}^{2q}2^{\lceil3h/2\rceil-1}/3^h
 =10f_a(1-(8/9)^q)<10.
\]

No approximation or source reset enters this identity. Subtracting the
interval contributions from the unrestricted maximum gives the stated
attained maximum. The strict upper bound ten is necessary in the later
counting argument; declaring resets free would invalidate the theorem.

Splitting the capped and complementary indices gives

\[
H_I-R_I-2H/3>
\bigl((\alpha+2\beta)K-2\beta(m-1)\bigr)/3
 -51J/5-2G/5.
\]

The unchanged normalized band threshold is strictly below `59/3`.
Multiplying these requirements by three yields the note's condition
`(alpha+2 beta)K-2 beta(m-1)>=153J/5+6G/5+59`.
Both the generic `G<=J+1` and initial `G<=J` constants follow exactly.

For the consecutive-block corollary, `G=1`,
`K>=3m/4-7/4`, and `J<=m/200`. The resulting margin is

\[
(4103m-12508611)/200000.
\]

Independent exact rational arithmetic gives margin `359/50000` at
`m=3049`; the slope is positive. The declared cut includes `K`, and
there is a nonempty free tail. The nonbase progression lower bound
`m>=3084` therefore suffices.

The strict extension example also checks: `3^12-2^19=7153>0`, so
`U_{p+12}>=U_p+19`. Restarting there gives maximum at position `p+13`
at least `U_p+20`, exceeding every permitted initial cap there, whose
largest value is `U_p+19`. Two positive even blocks are available under
the stated nonbase bound. These are excluded formal words outside every
allowed initial envelope whose constraints include position `p+13`;
inclusion between arbitrary fixed length/schedule families is not asserted.
The maximizing profile need not satisfy the actual source filter.

## Asymptotic scope and interpolation

Summing the uniform interval error bound `eta*h+M_eta` over `J`
intervals produces an error bounded in terms of `eta*m+M_eta*J`.
Thus `J=o(m)` gives the stated `2m/3` coverage boundary for each
schedule sequence. Uniformity in interval locations is valid; a common
cutoff for all unspecified little-o sequences is not implied. The final
note explicitly retains this distinction.

The all-one nonterminal lower profile lies under every cap because
`U_a>=t+(a-p)+1`. Its positive final increment supplies the fixed
terminal total. Lowering nonterminal coordinates in increasing order
preserves positivity, each cap, every barrier, and the endpoint total.
The existing strict `Gamma/6` step bound applies at every such step.
This proves a formal near-completion below the coverage boundary, with
the original candidate target and oddness conditions; it does not prove
complete source compatibility or exact equality to that candidate.

## Small editorial clarifications requested

The review requested two scope clarifications: quantify the asymptotic
result per sequence (or under a specified little-o bound), and explicitly
define the locally used `Gamma_0` inherited from the source contract.
Neither changes the finite exclusion theorem or its constants. Both
corrections are present in the final source version identified below.

## Verification scope

This review independently read and rederived the written proof and checked
the exact scalar arithmetic above in Python. It then read the complete
`verify_interrupted.py` implementation and reran it with a separate output
file, [interrupted_independent_receipt.json](interrupted_independent_receipt.json).
The rerun passes 7,528 exact assertions across 248 schedules, including
112 two-interval schedules, 64 adjacent restarts, and 48 separated
intervals. It enumerates 20,800 compositions, of which 11,398 satisfy
the barriers, and checks 1,050 coordinate interpolation steps.

The code compares affine-recurrence numerators from independently
enumerated compositions with the coordinate optimizer and closed
geometric formula. It exercises both neighboring and separated intervals,
the fixed terminal total, cap joins, complement counts, and strict
interpolation bounds. The small models do not assert prescribed-source
actualness. The rerun duplicates the author's finite verifier and is not
an additional disjoint collection of 7,528 tests. No older research or
Lean suite was replayed.

Final SHA-256 bindings:

| File | SHA-256 |
| --- | --- |
| `INTERRUPTED_ENVELOPES.md` | `e3da09282393b5f37f0ff52e9085999d096b5e7e60de6eeef12d2d7abbcfac5f` |
| `verify_interrupted.py` | `239c1832f7540ebdd27cc09890351d0e0cab72ebf1d86686f6d316e39aad21e9` |
| `family/interrupted_independent_receipt.json` | `3e67a75a7e9f8ef8c71e7ee25a4e823ded6485468af7dda4770f43591fcd2f8d` |
