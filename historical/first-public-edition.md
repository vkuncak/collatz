# Research map from the first public edition

This is the extended reading list and research summary from the project
README of 13 December 2026. The checkpoints, counts and open directions
below describe that edition. Run the commands from the repository root
at the [recorded revisions](../CONTINUATION.md#reading-resuming-and-publishing)
for the guide, report and consolidation validators. For the current work, see the [book](https://vkuncak.github.io/collatz/),
the [continuation record](../CONTINUATION.md) and the
[project instructions](../AGENTS.md).

## Where to start

* **Learn the problem.** Open [Collatz in Lean](../lean/book/README.md)
  locally. Begin with the example starting at 7, then choose a question
  in the [highlights](../lean/book/results.html). You can read the book without
  installing Lean. The HTML and Lean sources are authoritative. A
  [PDF for printing](../lean/book/Collatz-in-Lean.pdf) is available as a
  conventional fallback. Try the [complex explorer](../complex-explorer/README.md)
  to see how two extensions of the same integer map differ.
* **Find prior work.** The [related work chapter](../lean/book/related-work.html)
  links to papers and compares their conclusions. The
  [guide](../guide/README.md) introduces the arguments and the
  [report](../research_report/README.md) gives details and proofs.
* **Continue an investigation.** Start with the [current checkpoint](../CONTINUATION.md)
  and [project instructions](../AGENTS.md). They identify the open obligations,
  earlier attempts and verification commands. Use the [branch history](../research_directions/BRANCHES.md)
  to locate a particular result.
* **Check a claim.** Follow its Lean name to the proof, or its reference
  to the written argument. The [core project](../lean/README.md) and the
  [Mathlib project](../lean-mathlib/README.md) build separately. Check the
  hypotheses before applying a result to a new family of starts.

**Open question** Can every trajectory starting at a positive integer
congruent to $20\bmod 27$ reach 1 or meet the trajectory of a smaller
positive integer in that same class?

**Open question** How high can a trajectory climb relative to its
starting value? The [coordinated climbs](../guide/coordinated_climbs.md)
construction beats a single long climb by a growing logarithmic
factor at almost every bit length. A fixed increase in the exponent
remains open.

## Research by topic

* [Climbs with spaced falls](../research_directions/spaced-inverses-2026-12-13/README.md) · [Growth of parity words](../research_directions/word-growth-2026-12-13/README.md) · [Theorems and proofs](../research_report/coordinated_climbs.md) · [Lean](../lean/Collatz/Coordinated.lean).
* [Optimal prefixes](../research_directions/optimal-prefixes-2026-12-13/README.md) · [Literature comparison](../research_directions/optimal-prefixes-2026-12-13/RELATED.md) · [Formal scope](../lean/README.md#optimal-prefixes) · [PR #60](https://github.com/vkuncak/collatz/pull/60). See also [inverse competition](../research_directions/inverse-competition-2026-12-13/README.md) and [shifted runs](../research_directions/shifted-runs-2026-12-12/README.md).
* [Research guide](../guide/README.md) · [Markdown](../guide/collatz_research_guide.md) · [197-page PDF](../guide/collatz_research_guide.pdf). Chapter 3 links to the [nine related-work notes](../research_directions/related-work-notes-2026-12-12/README.md). Start at §3.12 for the density comparison, §§4.18–4.27 for sparse landings and induction, §§6.13–6.18 for modified maps, counting and first-passage times, and §9.2 for the next problem.
* [One class of landing indices](../research_directions/odd-landing-2026-12-12/README.md) · [Lean inverse](../lean/Collatz/ClassImage.lean) · [Executable maps](../lean/Collatz/SingleClass.lean). Convergence on $83\bmod128$ suffices. Restricting to targets of nondecreasing steps gives [111 progressions](../research_directions/odd-landing-2026-12-12/TIGHTER.md). The stopping condition remains $20\bmod27$ or 1.
* [Omitting every positive multiple of four](../research_directions/three-halvings-2026-12-12/README.md) · [Lean dynamics](../lean/Collatz/Retained.lean). The reduced map preserves convergence and the existence of positive cycles. This reduction changes the induction order. The numerically least failure could still start with three halvings.
* [Research report](../research_report/README.md) · [609-page PDF](../research_report/collatz_ordinal_report.pdf). Part XIV, §§94–96, treats marked returns and ordinal degree. Part XIII, §§90–93, studies optimal prefixes and finite horizons. Part XII, §§86–89, gives the proofs on inverse competition and exact rates. Part XI, §§82–85, studies exact first arrivals, ordinal ranks, least record paths and cycle words. Part X, §§79–81, covers the record clock, the Lean proof through $2^{22}$ and [verification costs](../research_directions/certified-prefix-2026-12-12/COST.md). Part IX, §§65–78, develops the index map and the new results. Part VIII, §§51–64, covers the earlier comparison and first-return theorems.
* [Lean project](../lean/README.md) · [Formal cycle theorem](../lean/Collatz/Hit.lean) · [First returns](../lean/Collatz/Return.lean) · [Loop correspondence](../lean/Collatz/Loops.lean). The project uses Lean 4.37.0-rc1 with the bundled standard library.
* [Landing on natural indices](../research_directions/landing-dynamics-2026-12-12/README.md) · [Lean proofs](../lean/DYNAMICS.md) · [Cycle lower bound](../research_directions/landing-dynamics-2026-12-12/CYCLES.md). See also [the sparse theorem](../lean/Collatz/Sparse.lean) and [formal proofs about modified maps](../lean/MODIFICATION.md).
* [Resume here](../CONTINUATION.md) · [Branch and review history](../research_directions/BRANCHES.md).

## What could force high ordinal degree?

[Guide §§4.39–4.40](../guide/collatz_research_guide.pdf#page=64) · [Report Part XIV](../research_report/collatz_ordinal_report.pdf#page=486) · [Lean inventory](../lean/README.md#finite-tuples-and-sparse-tests)

The [marked return](../research_directions/optimal-prefixes-2026-12-13/HYDRA.md) separates the cost of ordinary steps from visits requiring a new comparison. [Fixed finite tuples](../research_directions/optimal-prefixes-2026-12-13/TUPLES.md) give a primitive recursive time bound if their coordinates and the allowance for missed decreases are primitive recursive. Under a separate no-cycle hypothesis this test can be restricted to trajectories from arbitrarily widely separated marks. No need for unbounded degree has been established.

## How long can the same source remain optimal?

[Guide §§4.36–4.38](../guide/collatz_research_guide.pdf#page=62) · [Report Part XIII](../research_report/collatz_ordinal_report.pdf#page=481) · [Lean theorem](../lean/Collatz/Horizon.lean)

It would suffice if every positive index $n$ reached 1 from $9n-1$ or lost a comparison within $2^{22}$ times its bit length in shortcut steps. At equal endpoint and balance, a faster rival wins even from a higher source. Lean checks the implication, including repeated laps. Its premise remains open. [Sparse examples](../research_directions/optimal-prefixes-2026-12-13/BEYOND.md) survive beyond the input bits. [Signed mergers](../research_directions/optimal-prefixes-2026-12-13/EDIT.md) reduce the one-mismatch search to three tests under the stated floor. See §§3.15 and 6.23 of the guide for the comparison to prior work and the new counts.

## Inverse competition and exact rates

Read §§3.14, 4.34–4.35 and 6.21–6.22 of the guide. A smaller source can reach the same record at a different shortcut time. On the $9n-1$ section, indices 52 and 39 have the same third record even though every recorded value from 52 exceeds 52.

* [Every binary factor](../research_directions/inverse-competition-2026-12-13/PADDING.md) of length $m$ occurs on a least path of $7m+5$ steps. A restriction on interior patterns alone cannot settle the problem.
* [The distinct odd-image rate](../research_directions/inverse-competition-2026-12-13/ODD_RATE.md) is $0.9613731257\ldots$. Combining Leen and Alhawarat–Schimmelpfennig proves that the latter upper endpoint is exact.
* [The least-source density](../research_directions/inverse-competition-2026-12-13/RATE.md) has exponential rate $0.8958590683\ldots$, falling to $0.8759303612\ldots$ for outputs at least a fixed positive fraction of the input. These written limits do not exclude a fixed exceptional source.

## Sequences and least predecessors

* [Prescribed arrivals](../research_directions/shifted-runs-2026-12-12/COUNTS.md) give every sufficiently late first arrival for each sufficiently large fixed odd count in any progression. [Lean verifies terminating growth words](../lean/Collatz/Replay.lean).
* [The digit argument](../research_directions/shifted-runs-2026-12-12/WINDOW_RANK.md) excludes every fixed window of substring counts as a strict ordinal rank, even across one genuine landing.
* [Three records](../research_directions/shifted-runs-2026-12-12/TRIPLE.md) give image density $3/19$ and least-source density $32/101$. [The uniform bound](../research_directions/shifted-runs-2026-12-12/STRIP.md) controls every depth. The [formal scope](../lean/README.md#sequences-and-record-predecessors) and [test receipt](../lean/transitions_verification.txt) identify which claims are verified in Lean.
* [The cycle comparison](../research_directions/shifted-runs-2026-12-12/MECHANICAL.md) forces more than square-root many changes to every rotation of the balanced word along any family with growing least periods. Its asymptotic part uses external estimates.

## What is proved about cycles

Every nontrivial positive cycle **visits** $S=20+27\mathbb Z_{\ge0}$. The Lean proof covers the ordinary and shortcut maps. A decreasing natural-number rank gives a terminating search for one or a member of $S$. From a visit on a nontrivial cycle, `cycleStep` returns the first later visit on the same cycle. The executable evaluator `next?` also works on concrete members of $S$. For example `next? 47` gives `some 182`, while `next? 20` gives `none`. A positive return loop is equivalent to a nontrivial shortcut cycle. No such cycle is known.

## Which indices matter?

[Lean proves](../lean/Collatz/Sparse.lean) that every nonconverging
index orbit visits a **computable set of density zero** infinitely
often. The tests start at $6,9,15,18,24,26\bmod27$ and refine with
each ternary digit. On a positive cycle one point passes every depth.
The [proof and runnable examples](../research_directions/sparse-formalization-2026-12-12/README.md)
include a first-return map on the adaptive set. See also the
[literature comparison](../research_directions/sparse-formalization-2026-12-12/LITERATURE.md)
and the [earlier index study](../research_directions/index-restrictions-2026-12-12/README.md).

The [new research](../research_directions/sparse-descent-2026-12-12/README.md) gives explicit
families of smaller adaptive partners and strict first-return descents.
[Lean proves](../lean/Collatz/FourHalves.lean) that for $k\equiv4\bmod16$,
$F(k)$ decreases or duplicates the image of an earlier index outside
the class. A least failure in the full progression has at most three
initial halvings. See the [proof and example](../research_directions/adjacent-runs-2026-12-12/README.md)
and the [two remaining three-halving families](../research_directions/adjacent-runs-2026-12-12/THREE.md).

A second counting argument gives a
[computable subset](../research_directions/sparse-descent-2026-12-12/UNIFORM.md)
visited infinitely often by every nonconverging index orbit, with
$O(H^{\theta-10^{-12}})$ candidates in every interval of $H$ indices,
where $\theta=H_2(\log_3 2)$. These are ordinary mathematical proofs.
The tiny improvement in exponent comes with ineffective constants.
The bound counts targets and gives no bound on the density of starting
integers that fail to converge.

[The lecture comparison and first-passage theorem](../research_report/sections/landing_tao.tex)
separate counts of starts, reached heights and numbers of distinct
values. For any $f(k)\to\infty$ with $\log f(k)=o(\log k)$, the
first time to an index at most $f(k)$ is asymptotic to
$0.634710694\ldots\log_2 k$ jumps in logarithmic density. The
natural-density version uses a separate external transport estimate.

## The map on indices

Write $x=27k+20$. The self-map $F(k)=\lfloor L(x)/27\rfloor$ uses the
first positive landing in this class or at 1. Lean proves that Collatz
holds if and only if every index eventually reaches 0. The
[branch table](../research_directions/landing-dynamics-2026-12-12/README.md)
includes $F(8m+7)=9m+8$ and $F(64m+33)=81m+42$. The
[return law](../research_directions/landing-dynamics-2026-12-12/LAW.md)
gives about 7.59 shortcut steps per jump on average. A separate
[proof with exact arithmetic checks](../research_directions/landing-dynamics-2026-12-12/CYCLES.md)
gives at least 90 jumps per nontrivial cycle using published inputs.

## Research through 12 December

The [survivor study](../research_directions/survivor-constraints-2026-12-12/README.md) and [affine comparison study](../research_directions/affine-coalescence-2026-12-12/README.md) are merged in [#47](https://github.com/vkuncak/collatz/pull/47) and [#48](https://github.com/vkuncak/collatz/pull/48). [#49](https://github.com/vkuncak/collatz/pull/49) integrates these results into both reading editions and adds the Lean proof.

| Result | What changes |
|---|---|
| [Explicit smaller member](../research_directions/affine-coalescence-2026-12-12/BRIDGE.md) | For every repetition count the same formula gives a smaller member of $S$. One of the two continuations after an exact further odd run merges two steps later. |
| [Delays](../research_directions/affine-coalescence-2026-12-12/DELAYS.md) | No source deadline depending only on the initial repetition count can cover either designated stress progression. |
| [Affine coalescence](../research_directions/affine-coalescence-2026-12-12/COALESCENCE.md) | The class failure rate is of order $1/\sqrt n$ for a fixed nontrivial affine pair. Gap one gives a smaller Mersenne merger in relative density one. |
| [Direct descent](../research_directions/affine-coalescence-2026-12-12/DESCENT.md) | With $\lfloor B/3\rfloor$ initial odd inputs, the fraction failing descent by $2B$ is exponentially small in the specified sample. |
| [Individual exceptions](../research_directions/affine-coalescence-2026-12-12/POINTWISE.md) | Repeated factors and unequal tail clocks are restricted. [All gaps](../research_directions/affine-coalescence-2026-12-12/ALL_GAPS.md) can be delayed simultaneously. |
| [Three aligned trajectories](../research_directions/survivor-constraints-2026-12-12/GAPS.md) | After 59 steps past the respective ascents the comparison values are $Z+2$ and $3Z-5$. This gives a smaller-source merger on over 35% of the prescribed Mersenne parameter classes and a separate same-set theorem. |
| [Unrestricted early mergers](../research_directions/survivor-constraints-2026-12-12/DENSITY.md) | In the two stress progressions even unlimited incoming arms cover less than 0.9% and 2.4% respectively by the exit, in relative natural density. |
| [Actual prefix restrictions](../research_directions/survivor-constraints-2026-12-12/SHORTEST.md) | An explicit correction bound forces a shortest representation at each odd count for prefixes with distinct inputs of a least counterexample, using the published verification range. |

See [scope and checks](../research_directions/survivor-constraints-2026-12-12/CHECKS.md), [continuation](../CONTINUATION.md)
and the [branch map](../research_directions/BRANCHES.md). The
[December 9 assessment](../research_directions/strategy-assessment-2026-12-09/README.md)
records the previous strategy.

## Induction on visits to 20 modulo 27

The induction domain for the main search is
`S={x>0:x=20 modulo 27}`. Monks et al.,
[Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22), proves that every
divergent positive orbit and nontrivial positive cycle visits S. A valid
induction step reaches one or merges with a strictly smaller **member
of S**. An arbitrary smaller predecessor outside S does not suffice.

The repeated first-return word `111100` is the uniform stress test.
The current explicit remainder has `v_3(x−20)=17` and prescribed
prefix `(111100)^h0000011`, with `h>=15`. A finite-prefix failure
to descend is not nonconvergence. A complete system with finitely many
convergent bases also needs forward paths or genuine two-arm mergers;
pure smaller-ancestor descent cannot cover infinite S.

| Read | Established content and scope |
|---|---|
| [December 9 comparative assessment](../research_directions/strategy-assessment-2026-12-09/README.md) | Ranked proof directions, exact report/supplement boundary, source-preserving merger criteria, and the relative parity-tail target. |
| [Report and reading guide](../research_report/README.md) | Current reading map, source pins and verification scope. |
| [Sufficient-set merger program](../research_directions/sufficient-set-mergers-2026-12-08/README.md) | Exact induction bridge, an unbounded one-sixth family, additional merger classes, and explicit remaining inputs. |
| [Residual reductions](../research_directions/sufficient-set-residuals-2026-12-08/README.md) | Uniform inverse and forward-return refinements, scoped length barriers, and a common remainder. |
| [Recursive families and exact coverage](../research_directions/recursive-sufficient-set-2026-12-08/README.md) | Selected reductions at every ternary depth; the full eligible constructor collapses to one exact source test and misses annulus 17. |
| [Annulus forward calibration](../research_directions/annulus-forward-mergers-2026-12-08/README.md) | Six actual smaller-S returns and six proved infinite progression extensions; no uniform h cover. |
| [Sequence-existence generalization and literature review](../research_directions/sequence-existence-literature-2026-12-08/README.md) | Complete arithmetic for fixed word pairs, exact exit coordinates, and a primary-source plan for ancestor languages, exhaustive covers and termination certificates. |
| [Preserved endpoint criteria](../research_directions/endpoint-height-selection-2026-12-08/README.md) | Conditional full-exposure charge bounds and exact height limitations; the actual-source premise remains open. |

Generic endpoint-lattice optimization is paused pending a source-specific
charge-to-small-pair mechanism. The relative long-ascent estimate is now proved. The remaining obligation is pointwise.

## Verify

The [report validation](../research_report/report_validation.json) records 544 numbered statements and 520 proof environments across 192 TeX inputs. The [guide catalogue](../guide/guide_theorems.json) lists its 135 numbered statements. Run `python3 guide/validate.py` for the assembled guide. See the [guide verification record](../guide/VERIFICATION.md), [survivor checks](../research_directions/survivor-constraints-2026-12-12/CHECKS.md), [affine checks](../research_directions/affine-coalescence-2026-12-12/CHECKS.md) and [Lean replay commands](../lean/README.md).

Use Python 3.10 or newer. From the repository root:

```sh
python research_directions/strategy-assessment-2026-12-09/bounded_center_probe.py
python tools/check_consolidation.py
python research_report/check_sources.py
python research_directions/recursive-sufficient-set-2026-12-08/validate.py
python research_directions/annulus-forward-mergers-2026-12-08/calibrate_annulus.py
python research_directions/sequence-existence-literature-2026-12-08/validate.py
python tools/check_historical.py
```

The consolidation check verifies source preservation and the disposition
of the audited branch heads. The other drivers reproduce their declared
mathematical or integrity scopes. The new Lean project has a separate verification record. Build the report separately with Tectonic or a full
TeX installation:

```sh
bash research_report/build.sh
```

## Repository layout and history

| Directory | Contents |
|---|---|
| `lean/` | Standalone executable maps, cycle sufficiency, first returns and exact loop correspondence. |
| `guide/` | Tutorial, source catalogue, complete report result register and build scripts. |
| `research_report/` | Compiled PDF, LaTeX sources, reading guide, source manifest and build receipt. |
| `research_directions/` | Focused research proofs, exact computations, reviews and current branch map. |
| `collatz_ordinal/` | Certificate implementations and historical formal modules with frozen receipts. |
| `complex-explorer/` | Local real/complex interpolation explorer and its numerical limits. |
| `historical/` | Prior reports, verification cycles, archived branch plans and consolidation evidence. |
| `tools/` | Preservation checks and isolated historical replay support. |

The former root `research_overview/` and `output/` directories are
retired into the historical archive. All 150 relocated files retain
their original bytes under the [relocation ledger](relocations.json).
The four older branch-specific planning notes retain their separate
[import manifest](branch-plans-2026-12-08/IMPORT_MANIFEST.json).

The [consolidation archive](branch-consolidation-2026-12-08/README.md)
preserves the previous reading guide, 765-line continuation record,
branch policy and instructions exactly. These historical copies are
context, not competing current workflows.

Earlier cycle results and formal scope remain in the
[consolidated historical report](Collatz_Ordinal_Research_Report.md)
and [formal scope record](../collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md).
The recorded 246 Python test groups and 464 audited Lean declarations
retain their original scope. For an isolated historical replay use
`python tools/replay_historical.py --cycle 12`; see
[historical/README.md](README.md).
