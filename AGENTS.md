# Collatz project instructions

This repository belongs to the Collatz research project.

## Goal and autonomous checkpoints

The ultimate research goal is to prove the Collatz conjecture by completing
this strategy, including every implication needed for universal coverage.
A source-family result or conditional endpoint exclusion is an intermediate
milestone; completion means a valid argument for every positive integer.
Do not infer closeness to a proof from the number of intermediate results.

The user authorized autonomous continuation and stacked PR checkpoints on
8 December 2026. At each substantive milestone, publish a reviewable PR,
then continue on a new branch based on the preceding checkpoint without
waiting for the user to review or merge it. Set each PR's base to its
unmerged predecessor; if that predecessor is already merged, use the
appropriate updated main baseline. Record the stack, proof status, and
next concrete obligation in CONTINUATION.md. Preserve checkpoint commits
and verify published heads. This authorization does not include merging
or force-pushing PRs.

## Start and resume

- Read [CONTINUATION.md](CONTINUATION.md) for the current research objective,
  recorded results, outstanding proof obligations, and repository baseline.
- Read the linked component sources and report sections before extending a
  claim. Older checkpoints describe their own historical scope.
- Inspect the current branch and working tree before editing. Keep concurrent
  edits isolated when they would otherwise touch the same files.

## Mathematical status

- Distinguish proved statements, conditional implications, finite experimental
  evidence, conjectures, and progress notes whose proofs have not been recovered.
- Preserve the exact source, original descent target, time convention, horizon,
  source congruence, and every guard in a theorem's hypotheses.
- Give a proof for a uniform claim. Finite checks can test formulas and examples;
  they do not establish the uniform claim.
- Preserve frozen research sources and historical verification receipts. Record
  what was actually checked in the current round, without implying a new Lean
  replay or external peer review.

## Continuity and chat length

- At a substantive research milestone, record complete statements, proofs,
  experiments, limitations, and next steps in the appropriate repository files.
  Update CONTINUATION.md before handing work to another session.
- Preserve late chat-only research notes with their provenance and proof status
  before relying on them. Do not turn an announced result into an established
  theorem merely because a progress message calls it proved.
- Use a branch and PR for proposed repository updates. Verify the remote commit
  before reporting a successful push. Do not force-push or merge without the
  corresponding authorization.
- Once material is recorded in a commit or PR, keep the chat update concise:
  explain the new outcome, its limits, verification, and the commit/PR link.
  Refer to the recorded material instead of repeatedly copying it into chat.
- This workflow does not delete existing chat messages or guarantee that a
  conversation-length limit is reset. A successor session should resume from
  the repository checkpoint.
- Keep credentials out of repository files, committed URLs, and receipts.
