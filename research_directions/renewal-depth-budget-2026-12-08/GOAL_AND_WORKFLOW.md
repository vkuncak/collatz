# Goal and autonomous research checkpoints

Date: 8 December 2026.
Baseline: merged PR #33, main `47174a6d1089bac15c7f910cd7122cc40e57f62e`.

## User instruction and goal

The user instructed: "Now set the goal to prove Collatz conjecture by
completing this strategy. Make PRs as checkpoints and stack them one on
top of each other but continue right after without waiting on me."

The ultimate goal is a complete proof that every positive integer reaches
one under the Collatz map. The present source-family upper-bound problem
is an intermediate task. Every missing implication from that task to
universal coverage must be supplied explicitly. The goal is not a claim
that this strategy is sufficient or that a proof is close.

## Current mathematical gate

Keep the prescribed source progression, original Mersenne target, shortcut
clock, actual prefix, horizon, guards, and complete terminal congruence.
The immediate sufficient target is the uniform carry estimate
`e_(q+1)-e_(p+1)<=m/60` under its exact hypotheses. The current short-renewal
ledger reduces that target to a source count such as `40*B_*<=m`; this count
is unproved. Constant-slack residence and finite source refinement do not
by themselves supply it.

Even that upper bound would only close its retained strict-loss and
central-band implication. The strategy must also settle the remaining
bands, totals, residual branches, crossing budget, and complementary
certificate coverage before it proves the conjecture. The next stacked checkpoint will audit these quantifiers in detail.

## Authorized workflow

1. Work in parallel on precise proof obligations and reconcile independent
   derivations before relying on them.
2. Record complete statements, proofs, exact finite controls, limitations,
   and dependencies. Keep formal models separate from actual trajectories.
3. At a substantive milestone, update the report/checkpoint as appropriate,
   commit, push, verify the remote head, and open a PR.
4. Continue immediately on a branch based on that checkpoint. Target the
   preceding unmerged branch for the next PR so each diff is reviewable.
5. If a predecessor has already been merged, update the baseline honestly;
   do not attribute the user's merge to the assistant.
6. Preserve frozen sources and receipts. Do not merge or force-push unless
   separately authorized. No new approval is needed for the authorized
   research, report updates, branch creation, pushes, and checkpoint PRs.

A failed conjectural estimate is also a research outcome: give the exact
counterexample or obstruction, narrow the next task, and continue with a
justified direction. An unresolved lemma must remain explicitly unresolved.
Finite experiments and internal reviews do not replace a uniform proof or
supply external peer review or a fresh formal verification.
