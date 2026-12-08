# Independent review of the adjacent-cofactor upper certificate

Date: 8 December 2026. Reviewer: dynamics agent, distinct from the
arithmetic author. Baseline:
`d0f5c28f4d1c4d38492347faa4603fc5eb983255`.

**Result: pass.** The sole clarification requested during review was
that the layer cutoff `h` be an integer; the final proof and report
fragment include it. There is no remaining mathematical correction.
This is internal assistant review of ordinary proofs, code, and
transcription, not external peer review or formal verification.

## Bound files

All paths below are relative to
`research_directions/source-carry-upper-bound-2026-12-08/arithmetic/`.

| File | SHA-256 |
|---|---|
| `ADJACENT_COFACTOR_UPPER_CERTIFICATE.md` | `58e863b567c61fe49cedbfa0e5811f5fca8e12646ce5f571cc62fae5f2411249` |
| `report_fragment.tex` | `47065f2ace06ec4c826bf7d1392ee902c614f309cbe06188c4b2b1b3c41a5295` |
| `verify_adjacent_cofactors.py` | `e06dc9ca89fd8842d340266819756d95817cb960f8f5e8890c6eb9eaf4d3888f` |
| `validation.json` | `5e3f815675b088e1d76e6372fc1247431a1e9a5eae232bbac33b5680cd5ff01d` |

All four files were read. Every dependency digest in the receipt was
checked against the current file, and its category counts sum to the
reported **189,901** assertions. This review did not rerun the author's
suite or audit the external unit theorem anew.

## Counting theorem

The cofactor recurrence makes both unit-equation coordinates positive
and their sum exactly one. The identity
`v2(2^(S_i+7)/C_(i+1))=S_i+7` is exact because the denominator is odd.
Strictly increasing totals therefore prove injectivity across times,
without needing distinct actual states or an assumed return dictionary.

For a fixed ordered coset pair, the map
`(g,h) -> (g/h,1/h)` is an invertible multiplicative map. Its image has
rank at most `2 rho`. The variable vector `(1,2)` and the single fixed
coefficient vector add at most one rank each, yielding `2 rho+2`.
Substitution into the attributed Beukers--Schlickewei estimate gives
`2^(16 rho+24)`, and the union over ordered endpoint labels gives the
stated factor `K^2`. Overlapping cosets cause no problem after choosing
one label for each endpoint. The recurrence alone does not establish
that the canonical cofactors lie in those cosets; that premise is
correctly retained as open.

The input theorem is the same attributed rank-bound result already used
by the project. This review checks its application and ranks, without
claiming to verify or strengthen that external theorem.

## Transfer to an upper bound

The integer layer condition implies that unselected guarded indices
have `delta_i>=h+1`; hence their reciprocal coefficient is at most
`2^(-h-1) f_i`. Selected indices have reciprocal at most `f_i`.
This proves the layer decomposition, including its weighted-uncovered
version without any independence assumption.

At `h=3`, the factors are exactly `1/48` on the phase sum and `5/16`
on the selected-edge count. The rotation remainder is `1/80`.
The finite threshold identities were recomputed independently:

    beta/64 + (5/16)(50977/3000000) = 1/60,
    1/80 - (5/16)(1/25) = 0,
    4703*2593 - 12194703 = 176.

The stronger integer exception and complexity budgets sum to `m/60`;
their comparison with the finite threshold is valid from `m>=123`,
so the stated `m>=2593` range is safe. The distinction between excluding
a feasible loss failure and the ensuing fully compatible central-band
completion is preserved.

For a covered fraction `vartheta>0`, the inequality
`vartheta E_3<=M` proves the claimed replacement by `M/vartheta`,
including the empty selected set. If
`K_m^2 2^(16 rho_m)/vartheta_m=o(m)`, the fixed factor `2^24` does
not affect the limiting estimate. The upper slope `beta/64` is strictly
less than `1/60`; no actual-source coverage estimate is supplied by the
argument, and none is claimed.

## Block cancellation and ordinary height

The block numerator is odd because its first term is odd and all
later terms are even. Oddness of the starting cofactor proves the gcd
identity and shows that the dyadic valuation of the telescoped ratio
minus one remains exactly the first edge's `S_i+7`.

An earlier shallow visit contributes more than `1/48` to the later
carry. With a guarded block and a shallow starting checkpoint,
`Gamma_i<16` and `e_j-e_i<D/3`; these give the stated numerator bound.
The exact reduced denominator is `3^D C_i/gcd(C_i,C_j)`, since the
terminal cofactor is prime to three. Combining the inequalities gives
the claimed strict lower bound with denominator factor `256D 2^L`.
The conclusion concerns the height cost of this ordinary substitution;
it does not prohibit a further argument exploiting special structure.

## Driver and report

The driver has genuine independent controls for recurrence expansion,
pair injectivity, gcd cancellation, block precision, rational-coordinate
rank, layer decomposition, and threshold constants. Its 1,364 arbitrary
positive words and 72 guarded synthetic paths test algebra, not actual
nonbase source reachability. Synthetic coverage is explicitly used to
test the layer transfer, not to verify the external solution-count bound.

The actual base replay stops at the first barrier failure, index 216;
the selected shallow indices and carry interval remain within that
guarded prefix. It does not represent the full cut as guarded.

The report fragment faithfully transcribes the note's mathematical
statements, including the integer layer hypothesis, both added group
ranks, finite constants, fractional coverage, endpoint indexing, and
the optional reduced-height lemma. The open source coverage premise
and verification limits remain explicit. No rendered PDF inspection
is included in this review.
