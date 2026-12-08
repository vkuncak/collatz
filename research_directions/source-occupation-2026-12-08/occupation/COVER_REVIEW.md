# Independent internal review of the delayed bounded-ramp component

Date: 8 December 2026. Reviewer: the occupation/dynamics agent, distinct
from the cover author. Baseline:
`913aeaf033f797d4ae8affca5af1586c51fec18e`.

This is an internal assistant mathematical and transcription review. It
is not external peer review, a Lean replay, or an independent proof of
the imported rotation or Yu estimates. The reviewed files were read
without editing the cover author's directory.

## Reviewed and bound files

Paths below are relative to
`research_directions/source-occupation-2026-12-08/cover/`.

| File | SHA-256 |
|---|---|
| `DELAYED_BOUNDED_RAMP.md` | `5271a0cb31e251fb700806e85e46f931403468941e9a20ae73c714b5ef0eacf6` |
| `verify_delayed_ramp.py` | `acf09d279dea6a59498ecaa3dec465dc59a644cf3d920627db0f617c0d58f36a` |
| `report_fragment.tex` | `b24de41d21dc2101f9dc2829a0352290812aa06a3f269f9e89db6d19d350cf36` |
| `validation.json` | `c8ab2d31800b13275eb808c7a221ee339e02910868cc500730ac4104a15ff35a` |

The final receipt reports **421 exact assertions**, twelve independent
small schedule profiles, eighteen full-horizon formal profiles, and
three complete encoded-run controls at the unprotected prefix. I checked
all eleven receipt source bindings against their current bytes. I read
the complete driver and its final added run controls; I did not rerun
the suite or count its assertions a second time.

## Mathematical findings

**Pass; no mathematical correction requested.** In particular:

1. The delayed endpoint formula is exact. With
   `R=R_a+(H-H_a)/2`, both endpoint margins are bounded using
   `(H-3H_a)/6`. Keeping prefix and tail disjoint gives the error `9/5`
   and coefficients `35795` and `108477`. The threshold
   `H-3H_a>=245` makes the upper margin strictly positive because
   `Gamma<2`; the lower margin is also strict.
2. The last cap alone bounds the length of **every** block ending in
   the slack-one tail by ten, even if its start precedes that tail.
   Removing it saves its block charge and can add at most one gap, so
   the gain is at least `385230`. Mandatory trailing gaps and adjacent
   blocks are accounted for. The equality of the two optimized scores
   concerns the published sufficient criterion, not all possible
   endpoint tests.
3. The recursive bounded ramp and its closed minimum formula agree.
   The ceiling/floor hitting estimate is valid, including initial slack
   one. At initial slack zero, one or two valuations equal to one are
   sufficient because consecutive barrier increments one are impossible.
4. The arbitrary protected-prefix bound uses only positive increments
   and feasibility. From `e<=floor(L/6)` it gives `a<2L/3`; the integer
   endpoint inequality is then valid at `L=3500` and increases thereafter.
   No assumption about the valuation pattern of the protected prefix is
   inserted. If that prefix is actual, only that portion remains asserted
   actual.
5. The auxiliary band requirements are retained. The estimate
   `(s-t)-m>(L+n)/2-40>36`, the positive width calculation, and the
   original guard range are consistent with the stated horizon.
6. For the unprotected ramp, the first slack-one hit has valuation at
   least two and at most three. This prevents an extra odd run across
   the ramp/tail join. Including the initial halving and terminal oddness
   symbol, the complete encoded finite word has zero-runs at most five
   and one-runs at most two. Thus every pointwise imported run inequality
   is satisfied. This conclusion correctly concerns the formal encoded
   word and is not extended to arbitrary protected-prefix joins.
7. The occupation constants `89/204` and `623/204` follow from the
   protected-prefix window and rounding. The construction is compatible
   with large formal occupation, not an actual survivor construction.

## Driver and report checks

The driver computes all barriers by exact integer powers and bit lengths.
Its real band comparison uses common integer numerators for the original
affine endpoint and both band endpoints. The normalization factors in
`band_margins` and the reciprocal-mass denominator were checked directly.
Full profiles include minimal, mixed, triple, barrier, and slack-one
protected words, with both zero- and positive-slack joins.

Small cases compare the delayed-score claim against the frozen independent
schedule recurrence, then cross-check the linear optimizer. The negative
zero-block-cost control confirms that deleting tail blocks would fail if
the decisive charge were removed. The new encoded-run routine uses
`0`, then `1` followed by `a_i-1` zeros for each valuation, then the final
oddness symbol. Its timing and weakest-parameter inequality are correct.

The complete report fragment was read against the proof note. The initial
review requested the compact auxiliary-feasibility paragraph in the report;
the final fragment includes it. The final all-runs corollary and proof were
also inspected. Labels, formula directions, exact constants, and the
formal/actual scope are faithfully transcribed. No layout claim is made
here; rendered-PDF review is separate.

## Scope conclusion

The bounded-ramp theorem is a valid obstruction to obtaining the desired
cover or occupation conclusion from a protected prefix, bounded future
valuations, real affine source identity, and pointwise run estimates alone.
It leaves the complete growing source congruence unproved. It does not
exclude source-aware methods that use that missing condition.
