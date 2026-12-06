# Cycle 4: full integration under a fixed level-three selector

The unchanged cycle-2 exact-work potential, ordinal rank below omega squared,
and natural flattening were applied to the independently total level-three
selector from repeated_transfer. The new ordinal on recursive selector
dependencies is separate from these ranks on annotated rewriting.

All 34 selected replays completed without reaching the event limit. They
checked 10,226 ranked events: 9,934 rewrites and 292 certificate renewals.
Thirty runs reached one and four exposed the intended gaps.

Both leftmost and rightmost rewrite schedules reached one from
27, 95, 159, 199, 231, 239, 303, 327, 359, 367, 411, 415, 423, 447, and 1819.
Both schedules immediately reported a coverage gap at 703 and 927, with no
rewrite trace. Every recorded ranked event strictly lowered the inherited
natural ranking. The replay retains its existing finite event-limit guard;
the selector itself uses no arbitrary orbit-step fuel.

These are selected complete executions. They do not establish universal
coverage or that every input admitted for first descent ultimately reaches
one under this selector. The mathematical theorem applies to any fixed
independently total valid partial selector, with a gap preserved as a gap.

Two test groups and the exact experiment replay passed. The JSON contains
the full event records, and the combined cycle-4 receipt records the source
and output hashes.
