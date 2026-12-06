# Research checkpoints and continuation

Completed cycles: **1–10**. Read the current research report, revised plan,
`CHECKPOINT_CYCLE10.md`, and `NEXT_CYCLE11_NOTES.md`. Historical consolidated
reports/plans through cycle 9 are preserved alongside earlier checkpoints.

Totals: **186 Python test groups; 425 audited Lean declarations**, comprising
344 theorems and 81 definitions. Cycle 10 adds 21 groups and 55 declarations.
Combined replays, independent reviews, source/result hashes, and formal
axiom/representation audits passed.

The ordinal distinction is precise: the full arbitrary-reset abstraction
has intrinsic height omega²; retaining setup y<=n² gives exact natural
ranks and intrinsic height omega. Actual internal maximal phases now
supply this bound and yield a well-founded actual-reset call interface.
Python refinement and original-target clipping remain separate.

The current APIs offer a fixed default of three bursts and a separate
adaptive cap max(3,bit_length(n)). Every fixed cap is strictly weaker than
its successor. A named subclass has exact minimum burst count R, exact
frozen tier M, and M+R<=2B-3; the adaptive selector covers all of it.
Exact parameter counts quantify positive-density new subsets. Universal
coverage and inclusion of all generic fixed-cap languages remain unproved.

## Ready for the next run

No active research edits or reserved cycle-11 implementation remain from
this session. The concrete next tasks are:

1. Implement and prove complete a grammar permitting a maximal even
   connector of length b<=originalB after a failed first tail. The reviewed
   length lemma gives K<14B+25b<=39B, including immediate connector success.
2. Find a checked uniform new class and redo every frozen-base exclusion:
   the connector introduces 00, so the old no-00 argument cannot be reused.
3. Formalize original-target clipping within the actual internal phase,
   retaining the full maximal-run guards and the natural setup-rank bound.
4. Continue the concrete serialization/compiler/interpreter refinement as
   a separate bridge, with precisely stated coverage limitations.

Read NEXT_CYCLE11_NOTES.md before implementing; it contains a proposed
prefix and explicitly unproved tier/coverage obligations. Use new component
directories and preserve completed sources and receipts.

An hourly continuation is enabled. Before starting work, inspect current
Git state and any new active reservations; use an isolated worktree for
genuinely concurrent edits. Commit and push each reviewed milestone to
research/ordinal-collatz. Never force-push. Use the configured credential
helper without inspecting or copying its credential file. The user's
existing authorization covers research checkpoint pushes.
