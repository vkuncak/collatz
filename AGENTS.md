# Collatz project instructions

This repository belongs to the Collatz research project.

## Goal and autonomous checkpoints

The ultimate research goal is to prove the Collatz conjecture by completing
this strategy, including every implication needed for universal coverage.
A source-family result or conditional endpoint exclusion is an intermediate
milestone; completion means a valid argument for every positive integer.
Do not infer closeness to a proof from the number of intermediate results.

## Current research priority

The user's latest steering on 8 December 2026 makes smaller-source mergers
inside the sufficient set `S={x>0:x=20 mod27}` the main search. Verify and
retain the precise Monks et al. Theorem 6.4 coverage statement. A successful
induction certificate must reach one or merge with a strictly smaller
**member of S**. An arbitrary smaller predecessor outside S is not a
certificate for this induction. Track actual parity guards, integrality,
positivity, S membership and strict size separately.

Use repeated `111100` first returns as a uniform stress test: fixed-depth
coverage percentages do not account for the residue classes left as the
number of expanding returns grows. Keep long-initial-ascent samples as a
secondary actual-integer test. Any density theorem used on those samples
must give a relative estimate on the specified progression.

Pause further optimization of the endpoint lattice. Preserve completed
conditional results and their exact remaining gap. Reopen that route only
with a mechanism connecting excessive charge on the prescribed orbit to
the required small odd pair. Continue a pointwise Mersenne argument when it
offers original-target descent or a smaller-source merger on an explicit
unbounded parameter set; the existing endpoint deadline is not mandatory.

## Checkpoint workflow

The user's latest instruction on 8 December 2026 is to resume research
and publish **stacked PR checkpoints**, each based on the preceding PR
branch, so they can later be merged into main in order. This supersedes
the previous single-integration-branch preference. Main remains the
canonical home of merged work. After a coherent checkpoint is pushed
and its remote head verified, open its PR, create the next checkpoint
branch from that published head, and continue without waiting for review.

Record each active branch's exact base commit, parent branch/PR, focused
task, owned paths, and intended merge order in CONTINUATION.md and the
branch registry. Parallel mathematical directions normally share the
current checkpoint branch with separate owned directories. Only the
lead edits shared guidance/report files or mutates Git. Do not amend or
force-push a published checkpoint. If the user merges a parent PR,
fetch main and verify ancestry before updating the remaining stack.
Preserve frozen research components and historical workflow notes;
their older branch preferences do not override this current policy.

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
