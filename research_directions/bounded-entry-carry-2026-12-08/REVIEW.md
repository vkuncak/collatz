# Internal review of bounded-entry carry

Date: 8 December 2026. The authors and reviewers worked in separate owned
directories on the same integration branch. These are internal assistant
reviews, not external peer review or formal verification.

| Contribution | Separate reviewer and record | Outcome |
|---|---|---|
| Weighted deep-entry carry and source precision | [Strategy review](strategy/ARITHMETIC_REVIEW.md), [nine bindings](strategy/arithmetic_review.json) | Full proof, checker, receipt and TeX pass. Constants and negative controls were recomputed independently. |
| Short-cluster grammar and capacity scale | [Arithmetic review](arithmetic/DYNAMICS_REVIEW.md), [six bindings](arithmetic/dynamics_review.json) | Full proof and transcription pass; checker rerun reproduced 41,676 assertions byte for byte. Counts 8,39,95,155 were independently recomputed. |
| Marked real-band family and long-window injection | [Dynamics review](dynamics/STRATEGY_REVIEW.md), [seven bindings](dynamics/strategy_review.json) | Complete proof, code and transcription pass; read-only rerun reproduced 46,532 assertions. |

The lead also read all three ordinary proofs and reconciled their scopes.
The aggregate runs each new verifier and checks that its receipt remains
byte-identical to the independently reviewed input. Duplicate executions
and overlapping source bindings are not additional mathematical tests.

## Points that affect correctness

The hybrid ledger charges the actual excess of deep blocks, preserving
their small incoming carry. It does not replace the old fixed weights
by the smaller charge. Positive internal net drops use disjoint internal
transitions; only guards through q are needed for their total budget.
The six phase cases and undershoot monotonicity prove the D>=7 range.
The D=5,6 examples rule out extending that same formula downward.

The 512m target uses the original charged blocks and their anchor depth.
The six terminal weights retain their original meaning. The exact linear
gap is positive from m=2048785, with positive numerator 157391 at that
threshold. Its source premise is open. The 448 complete-word envelope
requires the following guard; the last q+1 crossing is excluded unless
that guard is separately supplied.

The 297-word grammar is an exact envelope with free phase and entry.
It does not assert that every word occurs for the fixed source. The
capacity result bounds a specified ceiling-capacity calculation from
below, not actual occupancy. Source-sensitive interval locations or
inconsistent cells can change that calculation's premises.

The marked family preserves both real band edges, positive valuations,
the critical total and original carry normalization. Isolated marks
bound mechanical intervals by 191 visits. Its overlapping-window proof
uses one equation for each distinct selected bit; each equation pins that
bit or determines it from later bits. Descending assignment therefore
justifies the count without assuming independence of overlapping windows.
The phase term, eleven entry offsets, grid losses and endpoint boundaries
are retained. No actual source or simultaneous CRT/location realization
is claimed.

Moving inverse precision generalizes the published shallow-source lemma.
Its zero high bits do not already force a small count. Fixed finite words
have arbitrarily large compatible source parameters, but those fixed
prefixes become deep; that observation does not refute the moving
bounded-entry target or all finite algorithms.

## Scope of fresh evidence

The fresh total is **228,481** assertions across the three suites.
The arithmetic controls include 6,090 formal blocks, 4,390 guarded relative
profiles and 200 actual base-source cuts. Dynamics enumerates the local
word envelope and checks the unguarded-crossing exception. Strategy uses
17 formal profiles, 12 exact long-word controls and 1,827 triangular
constraint systems. These are controls for written uniform proofs, not
finite evidence asserted to prove the uniform source budget.

No prior receipt count is reused. No new Lean replay, historical-suite
replay, nonbase full trajectory, source-count theorem or Collatz proof
is claimed. Future report compilation and visual inspection have their
own integration receipt; this source review does not claim them in advance.

## Review of the proposed next source target

The lead and the strategy reviewer separately checked
[NEXT_SOURCE_TARGET.md](NEXT_SOURCE_TARGET.md), SHA-256
`b84c138963cd92f50bb7710d8c6e9533aeb292b510aa5330f96e60efda56f330`.
Its first-overweight reduction passes: completed blocks agree with the
original partition, the single final block costs at most 100304, and a
shallow triggering anchor gives K>bit_length(j). Complete-word terminal
oddness then makes the actual canonical inverse residue equal to j. The
proposed nonzero-high-bit assertion would contradict that equality, but
the assertion is explicitly unproved and potentially stronger than the
required budget. The two-entry equations merely re-express the inherited
word condition and supply no new charge bound. This review adds no finite
assertions to the three-suite total.
