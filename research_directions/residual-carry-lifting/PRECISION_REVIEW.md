# Cross-review: carry precision and finite lifting

Reviewed: `CARRY_PRECISION_AND_FINITE_LIFTING.md`.

**Verdict: passed.** No mathematical correction is required. This is an
independent internal proof review, not external peer review or a statement
that the residual carry problem is solved.

The suffix formula has the correct chronological/reverse conventions.
For every formal word the endpoint differs from its final `k`-valuation
offset by `3^k` times a dyadic rational, so the stated ternary congruence
is valid before integrality. Once the endpoint is known to be odd integral,
the carry residue follows by inverting two. An interval of `M` integer
indices has diameter `M-1`; hence `3^k>=M`, including equality, gives at
most one carry. The one-candidate recovery rule has the correct shifted
residue and endpoint test.

The fixed-suffix predecessor numerator is odd, and its ternary divisibility
and positivity give a positive odd integer source. The complete terminal
oddness identity then supplies all intermediate exact valuations. The
note correctly leaves the match to the prescribed earlier checkpoint as
a separate obligation.

For `h<=s`, the source-cylinder congruence is equivalent to divisibility
of the formal endpoint numerator by `2^h`. Thus the endpoint grid is
exactly `2^(h-s) Z`. Intersecting it with a residue modulo `3^k` gives
spacing `3^k 2^(h-s)`, with no missing power of two or terminal oddness
bit. Strict real distance below that spacing is necessary for the stated
uniform implication. The retained-conductor identity `spacing=2 Lambda`
uses the censored total `u=s-h+1` correctly.

The explicit word `(2,...,2)` has offset `1-(3/4)^n` and is exact from
`R=1+2^(2n+1)`. Its formal perturbation by `2^h` has endpoint error
`2^h(3/4)^n`, exactly the first nonzero grid spacing at conductor `3^n`.
The hypotheses make this error strictly between zero and one, preserve
the partial source cylinder, and keep every formal checkpoint above the
stated target. The intermediate shortcut states in each two-division
block are larger than its endpoint as well. The odd endpoint is genuinely
nonintegral for the perturbed source because `h<2n` leaves a nontrivial
power-of-two denominator with odd numerator.

The proof-status distinctions are sound: logarithmic suffix depth
recovers a carry only after integrality; the full lifting test needs the
additional source precision; the countermodel is not a residual-family
survivor. None of these statements excludes the exact low carries left
by the independently derived Beatty-barrier pruning.
