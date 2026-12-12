# Collatz project instructions

This repository belongs to the Collatz research project.

## Goal and autonomous checkpoints

The ultimate research goal is to prove the Collatz conjecture by completing
this strategy, including every implication needed for universal coverage.
A source-family result or conditional endpoint exclusion is an intermediate
milestone; completion means a valid argument for every positive integer.
Do not infer closeness to a proof from the number of intermediate results.

## Current research priority

The 12 December change of direction is in the
[survivor research](research_directions/survivor-constraints-2026-12-12/README.md).
Investigate simultaneous restrictions on a hypothetical least
counterexample, including its shortest prefix representations, and
source-preserving mergers after long ascents. The earlier fixed-clock
cover cannot work on the designated stress progressions even with
unbounded incoming arms. Keep the induction domain and the chronology
of each claim explicit.

The December 8 strategy uses induction inside the sufficient set
`S={x>0:x=20 mod27}`. Verify and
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

The 9 December comparison of the report and later work is recorded in
[the strategy assessment](research_directions/strategy-assessment-2026-12-09/README.md).
Seek a uniform source-preserving forward/two-arm reduction or a complete
well-founded resolver. Fixed-budget ancestor languages are supporting
tools, not the proof objective. Retain the full annulus anchor 20,
early as well as post-exit meeting clocks, the original size target,
and the canonical least-counterexample guard. The bounded early-clock
pilot found no uniform contracting word through length 30 at clocks
1 through 5. The new density bound supersedes that finite test for
the specified stress progressions through their exit. Meetings after that exit remain available.

The secondary long-ascent objective now has an explicit sample-specific
parity-tail criterion. The inherited all-time ambient-density transfer
has incompatible exponents, so extracting better constants from that
same statement cannot prove the proposed deadline.

The preceding request was to generalize the sequence-existence techniques
and check relevant primary literature. Use the
[sequence-existence supplement](research_directions/sequence-existence-literature-2026-12-08/README.md)
for the exact fixed-word-pair compiler, normalized repeated-block states,
and the ancestor-language/complete-cover research plan. Distinguish finite
word realizability, a certificate for one specified source, and uniform
coverage. A compatible 2-adic path is not automatically a positive integer
orbit. Retain every unresolved residue class and the original size target.

Pause further optimization of the endpoint lattice. Preserve completed
conditional results and their exact remaining gap. Reopen that route only
with a mechanism connecting excessive charge on the prescribed orbit to
the required small odd pair. Continue a pointwise Mersenne argument when it
offers original-target descent or a smaller-source merger on an explicit
unbounded parameter set; the existing endpoint deadline is not mandatory.

## Consolidated checkpoint workflow

The guide was merged in PR #46. The active checkpoint is
[PR #47](https://github.com/vkuncak/collatz/pull/47) on
`research/survivor-constraints-2026-12-12`, based on main at
`7e7fa809a5ff6d4d70744f4e0aa1b261d0bf077d`. Main remains the canonical
resume point after merge. See [guide/PUBLICATION.md](guide/PUBLICATION.md)
for the earlier guide checkpoint.

Use [guide/README.md](guide/README.md) as the new onboarding entry
point. Preserve its status distinctions and source catalogues when
extending it. Edit chapter sources under `guide/parts/` and rebuild;
links in those fragments are relative to the assembled `guide/` directory.

Keep one active research branch and one PR to main. Do not automatically
create another stacked research branch under the superseded workflow.
Once a checkpoint is merged, fetch main, verify the published head's
ancestry, and resume from that consolidated baseline.

Record the active branch's exact base, imported heads, ownership and
publication in CONTINUATION.md and the branch registry. Parallel
directions use separate owned directories on the same active branch.
Only the lead edits shared guidance/report files or mutates Git.
Preserve frozen mathematical components and published commits. Do not
amend, force-push or delete historical branch references without the
corresponding authorization. Old branch names in frozen component notes
describe their original checkpoints and are not new work assignments.

The [branch registry](research_directions/BRANCHES.md) records the single
active research branch and the verified disposition of every live
branch inspected during consolidation. Update it when that status changes.

Preserve checkpoint commits, push coherent work before accumulating a
large unpublished local state, and verify published heads. The PR
workflow remains in place; merging or force-pushing requires the
corresponding authorization.

## Start and resume

- Read [the guide](guide/README.md) for the tutorial, theorem statements,
  literature, complete component map and reproduction instructions.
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
