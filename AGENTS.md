# Collatz project instructions

This repository belongs to the Collatz research project.

## Research goals and the two-hour rule

Study how the Collatz maps and their iterates behave. Bounds, extremal
examples, the structure of orbits, and the relation between the
largest value reached and the number of iterations required to reach
it are research goals in their own right. Specify the starting set,
the clock and whether a maximum is taken at one time or up to that
time. Translate between clocks when compressing a trajectory.

Proving the Collatz conjecture remains a goal. A proof requires a valid
argument for every positive integer. A theorem for a family of starts
or a conditional exclusion can be valuable independently. Do not infer
closeness to a universal proof from the number of intermediate results.

**Two-hour rule for every continuation.** If successive improvements to
the same constant would take the investigation past two hours, pause
that line before continuing. Count the whole sequence of refinements
across checkpoints and sessions. Review the [research report](research_report/README.md),
including its supplements, across all findings. Reassess priorities.
Record what the refinements changed, which other approaches now look
promising and why to resume or redirect the work in [CONTINUATION.md](CONTINUATION.md).
Carry the elapsed work forward there if a sequence is in progress.

## Maintaining the research record

Include relevant literature and the relation to our results in the
same checkpoints as new work. Refresh the report and guide at research
milestones. For algorithm comparisons prefer short, bounded experiments
with existing build artifacts. Native evaluation is welcome. Record its
extra axiom separately from kernel reduction. Avoid long Lean runs to
raise a cutoff when the question concerns the method.

## Book and public entry point

Keep the [README](README.md) focused on the [published book](https://vkuncak.github.io/collatz/).
Use the [extended reading list](historical/first-public-edition.md) for
the first edition's research map and [verification commands](historical/first-public-edition.md#verify).
Record new work in the guide, report, book and continuation record.

Follow the [book checks](lean/book/README.md#rebuild-and-check) before
pushing changes to the lessons, indices or indexed documents. Rebuild
the HTML and the render report together. The [Pages checks](lean/book/README.md#github-pages)
exercise the public layout. They do not compile Lean or verify the
mathematics. Keep the HTML and Lean sources authoritative and refresh
the [print fallback](lean/book/README.md#print-edition) at publication.

## Current research priority

Compare maximum height with iteration count. Use the same starting
band for $M(k,t)$ at a fixed shortcut time, the maximum after a fixed
number of falls and the latest time attainable with that fall budget.
Look for structural relations between them. Record which iteration
attains a bound and which starting number witnesses it. Distinguish
true samples from replacements by a different source with a common
future. See [the latest checkpoint](CONTINUATION.md) before resuming.

## Earlier ordinal priority

For ordinal questions read [the finite tuple test](research_directions/optimal-prefixes-2026-12-13/TUPLES.md)
and guide S59–S62. State the computation allowed for the labels.
Keep the cycle hypothesis in the separated family argument.
[The Lean inventory](lean/README.md#finite-tuples-and-sparse-tests)
distinguishes finite time bounds from recursion-theoretic consequences.

## Inverse competition priority

Read [the optimal prefix checkpoint](CONTINUATION.md) and guide
S55–S58 and D24–D25. A shorter rival at the same balance may
start higher. Keep prefix optimality distinct from minimizing
the source at a first record. [The Lean inventory](lean/README.md#optimal-prefixes)
identifies what is formal, and [the comparison](research_directions/optimal-prefixes-2026-12-13/RELATED.md)
records prior results. Investigate certificates for families
of inverse branches with many changes. Check the sparse examples
and the limits on bounded edits before extending a search.

## Earlier inverse competition priority

Read [the 13 December checkpoint](CONTINUATION.md) and
[the inverse competition results](research_directions/inverse-competition-2026-12-13/README.md).
For the $9n-1$ record clock follow one fixed putative least
nonterminating index across depths. Its paths must be least
representatives at every depth. Keep the actual inverse carries
when seeking a smaller competing source. Consult the
[formal scope](lean/README.md#inverse-competition)
and guide S51–S54 and D22–D23 before extending a claim.
Every interior word survives on some path. The exact density rates
leave a pointwise question. Can the same source continue minimizing
odd counts as in S54? Track the height and simplicity assumptions,
especially for cycles.
The general digit obstruction covers every fixed window.
Any proposed new ranking must explain what extra information
distinguishes the equal profiles.

## Earlier shifted-run priority

Read the [shifted-run research log](research_directions/shifted-runs-2026-12-12/README.md)
and [latest assessment](research_directions/shifted-runs-2026-12-12/SPREAD.md#assessment)
with the earlier guidance below. Keep the record clock at $9n-1$
distinct from the first-return clock at $27k+20$. Even a complete
set of local growth and reset formulas leaves uncontrolled switches.
The explicit complexity window still needs a hypothesis on the
specified source. Track that source when testing high-complexity
paths beyond the initial binary precision.

The preceding priority starts with [the single-class map](research_directions/odd-landing-2026-12-12/README.md)
and guide §§4.26–4.27 and 9.2. S40–S42 represent nondecreasing
first landings by a unique source in $83\bmod128$. For the resulting
111 progressions keep the original size threshold and study the next
steps after the shared image. Distinguish $F$, the compressed map
and its version renumbered on the natural numbers. In numerical order, S36 excludes four
or more initial halvings at a least failure in the full progression.
For exactly three, follow the unmarked S37 classes past the first
landing. Keep the original size threshold, including when the second
odd run is long. For the adaptive set, track the remaining classes after the new
12-step and 5-step comparison. Distinguish population estimates from
pointwise induction and original trajectories from the two
[modified maps](lean/MODIFICATION.md) verified in Lean.

Use [the general sparse theorem](lean/Collatz/Sparse.lean) and
[its proof outline](research_directions/sparse-formalization-2026-12-12/README.md).
The nested tests, adaptive sufficient set, uniform $19/20$ bound and
waiting times have Lean proofs. The sharper ballot estimates and
the literature appendices have ordinary proofs. Retain the
[earlier index restrictions](research_directions/index-restrictions-2026-12-12/README.md).
Distinguish mandatory visits from restrictions on
a least global counterexample. In induction inside a new subset,
the smaller comparison source must also belong to that subset.
Independent finite graph covers need not be nested. The graph
lower bound concerns projected walks only.

Use the [landing index](research_directions/landing-dynamics-2026-12-12/README.md)
and [additional Lean modules](lean/DYNAMICS.md) to study branch switches.
Keep the terminal state distinct from a visit to 20 when exact timing
matters. Retain the source index and elapsed shortcut times through
every jump. The written 90-jump lower bound relies on external results.
The Lean verification covers the relative period bound, exact affine
rules and convergence equivalence. Universal convergence remains open.

The [12 December results](research_directions/affine-coalescence-2026-12-12/README.md)
and the [survivor study](research_directions/survivor-constraints-2026-12-12/README.md)
redirect the pointwise search. Keep the actual source, both clocks and
the shortest-prefix restrictions. At the specified exit, the smaller
member `(9x-103)/16` handles the continuation `1^n00`. For `1^n01` keep
the inherited restrictions on the pair `k,9k+2` and allow unequal
clocks or other smaller sources. The unrestricted pair problem is
equivalent to Collatz. No deadline depending only on the initial
return count covers the two stress classes.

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

Retain the explicit test `v_3(x−20)=17` with prefix
`(111100)^h0000011` for `h≥15`. Failure to descend on that prefix
leaves the rest of the orbit undecided. With finitely many convergent
bases, smaller ancestors alone cannot cover all of S. Include forward
steps or genuine two-arm mergers in any proposed complete system.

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

The relative long-ascent objective is settled by Theorems D12–D13
in the guide. The density-one Mersenne comparison also leaves
pointwise exceptions. All smaller Mersenne gaps can be delayed.
The [Lean project](lean/README.md) proves cycle sufficiency and an
executable first-return correspondence. Its rank bounds one search
and may increase on the next return. Keep its scope separate from
the historical set-coded formal projects and the ordinary research
proofs.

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

The adjacent-run branch `research/adjacent-runs-2026-12-12` starts at
`436f841ac22a42983c8990e753fa2f5c469e8aaa`, the merge of [#55](https://github.com/vkuncak/collatz/pull/55).
See the registry for the post-merge import and scope.

[PR #54](https://github.com/vkuncak/collatz/pull/54) uses
`research/sparse-descent-2026-12-12` from verified main at
`bbed05035c6a3c9ea3f3a148054ee7205b342bf5`, the merge of #53.
The [registry](research_directions/BRANCHES.md) and
[handoff](CONTINUATION.md) record the proofs, checkpoints and ownership.

[PR #53](https://github.com/vkuncak/collatz/pull/53) uses
`lean/sparse-index-2026-12-12` from verified main at
`ac2ed3fd5fa5bf434d74f228dfb1001e85d3944c`, the merge of #52.
The registry and continuation record ownership and replay details.

[PR #52](https://github.com/vkuncak/collatz/pull/52) uses
`research/index-restrictions-2026-12-12` from verified main at
`a65cdcc6bcd38c97f6f5f9ff0b51ac8f7d423d40`, the merge of #51.
The registry and continuation record the new proofs and checks.

[PR #51](https://github.com/vkuncak/collatz/pull/51) records the landing
study on `research/landing-dynamics-2026-12-12` from the verified merge
of #50 at `ced21eeea7921fabcb2b3e350f1adcdcede06036`. See the
[registry](research_directions/BRANCHES.md) for scope and checkpoints.

The earlier mathematics and initial Lean project are on main through
[PR #49](https://github.com/vkuncak/collatz/pull/49).
[PR #50](https://github.com/vkuncak/collatz/pull/50) updates navigation
and pins the guide links on `docs/december-reading-links-2026-12-12`,
based on main at `cfcb4dc77275c3effb416106c43908006b104b2b`. The report and guide have
separately pinned inputs, described in [guide/PUBLICATION.md](guide/PUBLICATION.md).
After merge, resume from the consolidated main branch.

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
