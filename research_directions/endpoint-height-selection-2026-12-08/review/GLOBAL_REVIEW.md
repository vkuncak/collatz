# Independent review of endpoint arithmetic, full exposure and terminal selection

Date: 8 December 2026.

**Decision: accepted with the stated hypotheses.** This review covers
the final arithmetic proof and fragment, the two dynamics proofs and
their fragment, and `NEXT_SOURCE_STEP.md` with `selection_fragment.tex`.
It treats the new charge budgets and tiny-pair selection as sufficient,
unproved source conditions. It does not certify a uniform source count,
an actual nonbase endpoint, or a proof of Collatz.

The reviewer authored this component's separate
`strategy/CENTRAL_BAND_CANDIDATE_HEIGHT.md`. That note and its 483 primary
controls are **excluded** from this independent mathematical review.
Its independent review is assigned separately. No primary suite is
replayed or added to the independent count below.

## 1. Arithmetic: the new precision is available, but height still matters

The extension to `P_n=U_n+8` requires the actual critical endpoint; it
does not follow from a formal completion or guards only through the
old cut. The exact gain is `U_n-U_q+delta_q`, with barrier increments
one or two. The proof's `L/2` lower scale and `4L` precision cap preserve
the floor errors, and the exponent estimate remains valid for
`p<=a<=n`. The inherited direct-pair certificate therefore applies
with its unchanged constant. The explicit precision cap handles a
zero expression separately from the nonzero logarithmic argument.

The direct terminal-row height divides out the complete possible gcd:
`g<=3^(n-a)` is sufficient. It uses the actual central-band carry to
make the shifted cofactor positive and obtain `H>L/2`. It does not
assume a bounded gcd that the endpoint hypothesis has not supplied.

For the integer recentering, the full gcd is exactly
`gcd(3^(n-a),Y-Y_c)`. The zero deviation has reduced pair
`(1,-E_a)` and is not a low-height logarithmic relation. For signed odd
rational centers, the ratio `D/A` remains larger than `E_a/2` in
absolute value; a nonzero reduced first coordinate then forces the
claimed height, independently of cancellation in the common factor.

The terminal-lift span identity is exact, including negative integer
coefficients. Its odd saturation is the full one-congruence lattice.
The advertised three-endpoint representation applies **after odd-gcd
reduction**; it is not equality of their unreduced integer spans. The
independent controls exhibit that distinction on actual base rows:
at anchor 207, witness transition `209->210`, and terminal 212, the
three selected weighted rows have index `9*2^B`, while adding the
incoming row gives index `2^B`. The same witness supplies the exact
vertical generator. This is a finite check of the necessary scope,
not an assertion that endpoint 212 is the declared critical endpoint.

The primary arithmetic checker distinguishes actual prefix identities
from algebraic candidate labels. No alternate label is claimed to be
an additional actual endpoint of the same source.

## 2. Dynamics: the longer partition changes the source obligation

The main ledger partitions exactly `p,...,n-1`, for `m` visits. Its
costs telescope to `e_n-e_p`; the initial and final visits are each
included once. The cut-local definition reads only totals through the
last visit and retains the true final truncated block. No guard at
`n+1`, or crossing valuation after the final visit, enters the local
bound. Full survivor guards through the endpoint are explicitly
required for the later contradiction; terminal `Y>=N` alone would
not supply them.

The six prices are the inherited terminal-depth excess bounds. The
main charge has no entry cutoff. The new `Q=n-1` partition is not the
old `q` partition plus a separately restarted tail: extending the old
last block can change its length, terminal level and charge.

The independent checker gives a source-preserving negative control of
any monotonicity assumption. On the actual base trajectory, the
original partition through cut 205 has last block
`(a,c,ell,u,sigma)=(204,205,1,3,5)` and total weight 12821. Extending
the same guarded trajectory through cut 206 changes that block to
`(204,206,2,2,6)` and makes the total weight zero. These are earlier
actual prefixes, with no critical-band continuation asserted.

The central-band lower normalization applies to `e_n-e_p`, not to a
reset carry. Its coarse bound is strict because `Gamma<2` and the
remaining incoming term is positive. The all-charge rational gaps,
first positive integers 5704 and 1598, and their preceding negative
margins check exactly.

The optional cutoff-nine alternative is separately defined on the
same new interval. Its first-block proof has a complete stop already
before the old cut. It uses `m-1` remaining visits and
`e_n-e_(p+1)`; subtracting the initial visit leaves a positive
`4/(9 Gamma_p)` in the lower corridor. Its thresholds 42047 and 747
also check exactly. These different weight premises are not conflated.

The primary dynamics receipt correctly separates actual base descent,
full original-phase formal profiles and ordinary local incoming-state
examples. The formal central profile is explicitly nonactual, including
its first wrong source valuation and nonintegral terminal endpoint.

## 3. The incoming-state correction is a bounded, additive refinement

For `h=v_2(y_q+1)`, the next `h-1` valuations are one and the next is
at least two. The recurrence for inverse coefficients gives the exact
future excess as a sum of distinct nonnegative jumps, with weights
`1-(2/3)^(n-i)`. The first forced non-one term gives the stated
positive correction only for `h<t`. At `h=t` the internal minimum is
attained and the final exact valuation remains constrained by its
displayed oddness equation. When `h>t`, total `M=t` contradicts the
critical contract's `M>t`.

The full cofactor is retained in the formula for `h`. A single
correction is less than `2/(3 Gamma_q)` and therefore does not supply
the missing linear occupation estimate. Later jump terms may be added
only at distinct indices; the proof does not sum overlapping restarted
minima. The independent local controls are expressly ordinary odd
starts with a free coefficient phase, separately from the actual-source
cofactor check.

## 4. Root selection: terminal indices, rounding and nonvanishing

Every newly charged terminal has slack at most five. At a terminal
`a<=n-15`, the next fifteen guarded valuations total at most
`24+5=29`, by `3^15<2^24`; hence they contain a one. The witness may
end at `n`, and only the fourteen terminal positions `n-14,...,n-1`
are ineligible. The true final block is counted exactly once.

The further early exclusion removes `ceil(L/3)-16` possible indices.
This gives the exact late-anchor lower count
`floor(21000m/100304)+3-ceil(L/3)`. The stated rational lower estimate
with numerator `25696L-606784` is positive throughout the retained
range. These are distinct terminal positions, not independent source
residues.

For a late anchor, `E_a>2^(2L)`, while `B<=P_n<4L` bounds the ordinary
pigeonhole residual below `2^(2L)`. Its linear-form expression is
therefore positive. The construction does not guarantee that its first
coordinate is odd. Exact dyadic division loses precision; a new
coefficient representation at that lower precision needs to remain in
the valuation-one witness range. Neither nonvanishing nor the number
of anchors yields the tiny pair demanded by the sufficient certificate.

## 5. Reproducible scope and binding

Run from the repository root:

```sh
python research_directions/endpoint-height-selection-2026-12-08/review/verify_global_review.py
```

The independent driver records 318 focused controls. They cover actual
base cofactor and lattice identities, complete reduction under exact
and signed rational recentering, the three-row index qualification,
actual cut-local ledgers and the nonmonotone final block, the four
budget thresholds, the incoming-state boundary cases, and root terminal
rounding and source-power nonvanishing. They also scan the three
reviewed report fragments for forbidden control bytes and require raw
source paths that resolve to existing repository files.

All 19 bindings in the two primary receipts are verified as an
integrity check, separately from the independent mathematical count.
The final review receipt binds the reviewed inputs, relevant frozen
dependencies, this narrative, its driver and its control receipt.
No external peer review, Lean replay, full nonbase computation, or
visual PDF inspection is claimed by this review.
