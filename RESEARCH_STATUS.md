# Research checkpoints

Completed cycles: **1–6**. Read the current consolidated
`Collatz_Ordinal_Research_Report.md`, `Collatz_Ordinal_Revised_Plan.md`, and
`CHECKPOINT_CYCLE6.md`. The report and plan now replace the old cycle-3
overview; historical files remain preserved.

Current totals are **118 Python test groups** and **259 audited Lean public
declarations**. The cycle-6 combined replay passed 14 new groups and both
experiment jobs. Independent reviews cover its finite-bank separation,
parser bound, exact density accounting, and minimum-input parameter proof.
The formal component adds the actual internal ranked dependency graph.

The hierarchy remains strictly incomplete at every finite level. The sharp
adaptive grammar has h>=3, exact minimum tier t+1, a finite input-derived
parser, and an S_3 fallback. Its least new grammar input outside S_3 is
23,379,963. Universal coverage and Collatz termination remain open.

## Active cycle 7 reservations

The current session is working in the sibling research workspace. These
scoped tasks are reserved until its next checkpoint:

- General terminal ladders with arbitrary q>=4 and exact affine cutoff,
  removing the conservative q=2h condition and multiplier budget.
- A complete recognizer for this larger language using a proved 5*bitlength(n)
  pre-tail budget; accepted full words have length below6*bitlength(n).
- Exact coverage accounting for nested tail cylinders and cutoff exceptions.
- A finite parameter proof of the least new language input outside S_3 and
  a fresh all-index reset obstruction for the larger language.
- Internal normalized residue/cutoff representation and its bridge to the
  already-checked dyadic progression theorem.

These tasks are in progress, not yet part of the verified checkpoint. A
continuation should inspect current work before duplicating them. Use
isolated worktrees if genuinely concurrent edits are needed.

An hourly continuation task is configured. Continue from verified results,
preserve earlier receipts, and commit and push reviewed milestones. Never
force-push. Use the configured credential helper without reading or copying
its credential file into any source artifact.

A decreasing proof dependency rank and a total partial selector do not
supply universal coverage. Keep original-target descent, exact guards,
reset control, and independent termination explicit in every extension.
