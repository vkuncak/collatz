# Integrated residual manuscript review

**FINAL PASS.** The one definition clarification below has been adopted
and verified; no required corrections remain.

I reviewed the complete integrated sources
`research_report/sections/separated_block_certificates.tex` and
`research_report/sections/separated_block_moduli.tex` in
`collatz-block-certificates` against the independently checked research
notes and final 31,744-check receipt.

Reviewed final source hashes:

- `separated_block_certificates.tex`:
  `7910da35b0909b657833647fcad9781bd84ea4666183e0fc45190638be6581cd`.
- `separated_block_moduli.tex`:
  `8a4792dc272079fb3eca556fe554a186d23155dea5d4c13e4d491e23ed6d45c5`.

## Findings

The carry-certificate exposition preserves the correct feasibility
condition. The maximum coordinates are stated only for a feasible
completion class, and the loss proposition assumes that extending the
actual prefix preserves feasibility. Its proof also handles the
alternative that the extension makes the class infeasible. The sum
correctly includes the q-th cumulative coordinate and stops strictly
before the free middle endpoint.

The center-defect identity is used at equal full lengths and totals, so
the center contribution cancels. The manuscript correctly identifies
the exact loss budget as a reformulation of existing sharp extrema,
not an independent estimate. It never calls the required numerator an
attained word.

The two finite exclusions are separate throughout:

- Prefix 19 excludes every guarded middle to Y through the chosen
  nine-step suffix. It uses three additional actual valuations, total
  `S_19=55`, and 56 complete normalized-source bits, four beyond the
  previous 52 bits.
- Prefix 32 excludes Y without fixing a suffix, at the same source,
  horizon 346 and total 639. It uses `S_32=82` and 83 normalized-source
  bits. Other carries and other totals are expressly left open.

The preceding prefix-18 and prefix-31 statements assert containment in
the sharp interval hull, not discrete attainability or actualness.
Their signs and the displayed rational margins agree with the reviewed
certificates. The original-target guards and maximizing-word attainment
are retained. The text explicitly preserves the bounded-suffix bulk
theorem and does not promote an upper-edge example to an all-carry
exclusion.

The saturation appendix correctly restricts its general conclusion to
moduli coprime to six. The fixed slot lengths and totals justify additive
switch increments, the geometric width formula, and the first-different
bit statement. The unit-translation proof does not assume
equidistribution. Larger verified moduli are labeled finite controls,
not a new sufficient threshold.

The formal family retains only the 52-bit source prefix, not the full
source condition. All-switch guard coverage follows from its upper
envelope; the valuation-89 buffer is correctly placed after the slots.
The tiny interval is explicitly about 141.299 below J71.

The J0 qualification is now fully correct: the prefix-16 interval WITH
the fixed J71 suffix excludes J0 and J0 fails that suffix congruence;
the broader interval WITHOUT a fixed suffix retains J0, with lower
endpoint approximately `Y0-0.108304958127`. Thus the narrow modular
family supplies no endpoint retained by the complete fixed-suffix test.

The claim that even two low pair slots force the maximum below J71 is
also consistent with the exact p19 certificate. The largest two-slot
prefix has cumulative positions `(53,54,56,57)` after the fixed prefix.
Compared with the p19 maximum, the only additional effects are the
increase from 55 to 56 at index 19 and the decrease from 123 to 57 at
index 20. Their total numerator change is

    3^325(7*2^55-2^123)<0.

Thus its maximum is below the already excluding p19 maximum; every
other two-slot choice is no larger. No additional broad test is needed.

## Definition precision

One small wording correction was requested and adopted by root: A
and B in the commutator paragraph are now **nonempty** valuation blocks.
This makes the displayed centers well-defined, since an empty word
would have `3^0-2^0=0`. The verification catalogue and intended result
already use nonempty words. No mathematical result changes.
I verified that this qualifier is the only change to the two files
after my full review.

No other necessary correction was found. No source files were edited
by this reviewer. This review is an ordinary proof/exposition review,
not proof-assistant certification or an additional test suite.
