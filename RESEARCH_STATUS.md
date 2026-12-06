# Research checkpoints and continuation

Quick orientation: [one-page overview](ONE_PAGE_OVERVIEW.md), [PDF](output/pdf/Collatz_One_Page_Overview.pdf), and [what the results imply about counterexample bounds](COUNTEREXAMPLE_BOUNDS.md).

Completed cycles: **1–12**. Read the current research report, revised plan,
CHECKPOINT_CYCLE12.md, and NEXT_CYCLE13_NOTES.md. Historical consolidated
reports/plans through cycle 11 remain alongside earlier checkpoints.

Totals: **246 Python test groups; 464 audited Lean declarations**, comprising
378 theorems and 86 definitions. Cycle 12 adds 31 groups and three
experiment jobs, with a complete independent review. It adds no Lean
declarations. All 188 recorded formal artifacts from cycles 1–11 remain
unchanged; the last full formal replay remains cycle 11.

The ordinal distinction remains precise: arbitrary positive setup
resets have intrinsic height omega squared; retaining setup y<=n²
gives exact natural ranks and height omega. Actual internal maximal
phases and their retained-target clipped endpoints supply that bound.
Concrete Python refinement and universal coverage remain open.

The current public API is
collatz_ordinal.connector_tails.parser.select_certificate.
It allows a direct tail after a maximal even connector, uses the complete
39B bound and exact nonterminal-entry guard, and preserves the entire
cycle-11 public fallback. General named preliminary phase lists have
exact tier m+1; m>=3 gives whole-class strict public gain with subset
density approximately 9.279408135690534e-8.

## Ready for the next run

All cycle-12 implementations and receipts are complete and frozen.
The earlier active reservation is cleared. No cycle-13 implementation
is reserved or included in this checkpoint.

The concrete next tasks are:

1. Implement complete recognition for a supplied finite number R of
   tails and maximal connectors, using the reviewed bound
   K<[90((4/3)^R-1)+R]B and all entry>1/endpoint/cap guards.
2. Prove uniform new coverage beyond the cycle-12 wrapper and perform
   a fresh frozen-source audit for multiple separated zero blocks.
   Investigate repeated expanding bridges without assuming their tiers.
3. Refine the executable division/bit-length clipping formula to the
   internal least-crossing specification, preserving full guards.
4. Continue concrete serialization/compiler/interpreter refinement
   with explicit scope and without a universal coverage premise.

The reset family j congruent to 6 modulo 32 needs another one-step
connector, and even its endpoint stays above the original target.
This is an infinite raw grammar gap; an infinite public gap is not claimed.

NEXT_CYCLE13_NOTES.md contains the full weighted bound, independent
reviews, exact special-case checks, and unresolved proof obligations.
Use new component directories and preserve all completed artifacts.
Inspect current Git state and reservations before edits; use an isolated
worktree for genuinely concurrent work.

## Git and scheduled-run handoff

The previous scheduled run could not access the authenticated checkout
and did not push. Current live-session read and write access works;
the cycle-11 checkpoint b4d77b2efe35b5643e8eb72a5e4a9b7c98615cb4
was pushed and verified against the remote. The retained failure report
does not establish a GitHub outage or token problem. Future scheduled
environment/credential handoff remains unverified.
See RESUMPTION_2026-12-06.md for the evidence and its limits.

An hourly continuation remains enabled. Push reviewed milestones to
research/ordinal-collatz, using the configured credential helper without
inspecting or copying its credential file. Existing user authorization
covers these checkpoints. Never force-push; verify the exact remote
commit before reporting a successful push.
