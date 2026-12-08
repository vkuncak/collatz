# Collatz project instructions

This repository belongs to the Collatz research project.

## Goal and autonomous checkpoints

The ultimate research goal is to prove the Collatz conjecture by completing
this strategy, including every implication needed for universal coverage.
A source-family result or conditional endpoint exclusion is an intermediate
milestone; completion means a valid argument for every positive integer.
Do not infer closeness to a proof from the number of intermediate results.

The user authorized autonomous research and PR checkpoints on 8 December
2026, then requested that research be consolidated on main wherever
possible. Treat main as the canonical home of completed work. Prefer one
temporary integration/PR branch based on current main; keep parallel
research directions in separate directories on that branch. Continue
authorized research without waiting for review, recording coherent
checkpoint commits on the current integration branch while its PR is
open. Keep its description and CONTINUATION.md current as scope grows.

After the user merges a checkpoint, fetch main and continue from that
updated baseline. Avoid creating a long stack or a separate branch for
each mathematical direction. If an additional branch is necessary for
isolation, record its name, exact base, focused task, owned paths,
dependencies, and intended integration order in CONTINUATION.md; include
instructions that prevent parallel edits to shared files. The latest
main-consolidation preference supersedes the earlier default of opening
a new stacked branch after every milestone. Frozen historical workflow
notes retain their original dates and do not override this policy.

The [branch registry](research_directions/BRANCHES.md) records current
ownership and the disposition of older remote tips. Update it whenever
an active branch's role or integration order changes.

Preserve checkpoint commits, push coherent work before accumulating a
large unpublished local state, and verify published heads. The PR
workflow remains in place; merging or force-pushing requires the
corresponding authorization.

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
