# Resuming the research

## The exact state of the project

The project has rigorous local reductions, explicit infinite families, source-dependent conditional implications, finite experimental controls, and several proved obstructions to simple globalizations. It does not have a proof that every positive integer descends, a proof that every sufficient-set member obtains a smaller-source merger, or a complete terminating resolver for the remaining classes.

The current global objective is unchanged: prove Collatz. The most direct route in this repository is now the induction on $S$ in Theorem S2. The older Mersenne and endpoint work remains valuable where it can deliver descent below the original source or a usable merger. The long-ascent sample is a secondary test of whether a statistical argument controls the actual integers that motivated it. This priority follows the user's steering and the [9 December assessment](../research_directions/strategy-assessment-2026-12-09/README.md); it is a research judgment, not a theorem that one route must succeed.

The guide is built from main after PR 45 was merged.[^resume-baseline] Its predecessor research head is an ancestor of that main.[^resume-predecessor] The guide's own publication is recorded in [PUBLICATION.md](PUBLICATION.md). Subsequent researchers should read the live [CONTINUATION.md](../CONTINUATION.md) before treating this dated snapshot as the current state.

[^resume-baseline]: Guide baseline commit: `59b2ffe9185bb72d2fff44e9c85cc4d72f9f7ee2`.

[^resume-predecessor]: Predecessor research head: `c38ffb1d8e4f9e50948881e68ef15661d2ea9ff5`.

## Priority 1: a source-preserving merger that survives unbounded expansion

The next primary theorem should address a genuinely unbounded family of actual sources. The most discriminating current test is the exact annulus

$$
v_3(x-20)=17,
$$

combined with an actual initial word

$$
(111100)^h0000011,\qquad h\ge15.
$$

The family consists of positive ordinary integers satisfying the full CRT conditions in Theorem S19. It defeats the eligible recursive EE-seeded constructor and remains above its original start through the displayed prefix. Those statements do not exclude other inverse constructions, earlier meeting points, or later descent. They explain why a fixed-depth forward search or an improvement of the same constructor is not an adequate next theorem.

A useful first result could take either form:

1. An explicit rule, with parameters allowed to grow with $h$, producing $y\in S$, $0<y<x$, and actual words that meet from $x$ and $y$ for an entire source class. It must state the complement left by its guards and how that complement behaves as $h$ grows.
2. A complete state transition system that retains every unresolved alternative and satisfies Theorem R9, or a corresponding well-founded proof-tree theorem. A residue split is complete only after all its cases have been discharged.

Covering this annulus would still be an intermediate result. To finish the proof, the resulting reductions must combine with the other proved families to cover every unresolved member of $S$, or establish a domain-wide resolver. A successful stress test is not a substitute for the final coverage ledger.

### Choose the certificate representation before searching

A direct ancestor, an orbit meeting at an early forward checkpoint, and an orbit meeting after the expanding stretch are distinct search spaces. The direct-depth barrier applies to the first. The post-prefix length and odd-budget barriers apply to their stated meeting clocks. Neither justifies discarding early two-arm mergers.

The full-anchor center identity in Theorem S22 is a promising organizer because it preserves thirteen additional ternary digits compared with the coarse periodic center. Use it to derive guards and size inequalities before enumeration. Retain $x$ as the strict comparison target. If a candidate has slope one, check its displacement instead of silently treating every slope-one word as identity; the recorded bounded experiment found only identity cases, which is a finite fact.

The fixed-word-pair compiler is the reference semantics. Any acceleration by automata, inverse regular expressions, a solver or a macro language should produce data that can be expanded back into that semantics. A complete grammar needs a proof about all of its words and a proof that its successful source classes cover the required inputs. Those are separate obligations.

### Keep the least-counterexample information

The canonical representative on a dyadic ray supplies additional inequalities for a hypothetical least bad member of $S$. Theorems S4 and S5 retain those restrictions. They are usable information about the prescribed orbit, unlike independently choosing favorable residue representatives at later checkpoints.

A new potential or rank should state where it uses that least-counterexample premise. It may depend on the original source, a guarded checkpoint, accumulated history or unresolved obligations. The fixed-feature no-go results in Chapter 7 do not rule out every such enriched state. Conversely, declaring the value to be an ordinal does not repair an unproved decrease.

## Priority 2: a relative theorem for the long-ascent sample

Fix

$$
h=\lfloor b/3\rfloor,\quad N=2^{b-h},\quad
n_a=2^ha-1,\quad N<a\le2N.
$$

The target is that the fraction failing to descend below $n_a$ by shortcut time $2b$ tends to zero. The exact prefix lands at $m_a=3^ha-1$. Theorem D8 reduces the target to a tail estimate for the odd count during the remaining $q=2b-h$ steps.

One explicit sufficient estimate is

$$
\frac1N\sum_{N<a\le2N}
\exp\!\left(0.2\left[R_a-\frac q2\right]\right)
\le C e^{0.01b}
$$

for a constant $C$ independent of $b$. This estimate is unproved. It is useful because it names the exact deterministic sample and the exact statistic to control. Proving a weaker upper-tail estimate above any fixed $0<\delta<2/\log_2 3-7/6$ would already establish the relative density-one target.

A concrete continuation is to expose a partial parity word, retain the exact interval of parameters surviving the original-target inequalities, and study the weighted affine pushforwards of those intervals. Chapter 6 explains why merely splitting earlier does not create more independent bits: without new arithmetic information the free window still ends at time $b$.

Do not try to rescue the incompatible ambient exponents of Theorem D7 solely by improving numerical constants. A new theorem needs a different scope, such as a sample-specific bad-event estimate or a deadline estimate that avoids the all-time exceptional-set obstruction. Even success here could leave every pure Mersenne source exceptional; its significance would be relative control beyond the automatic parity window.

## Priority 3: retain a broad pointwise descent objective

For the Mersenne program, the simplest useful continuation is not necessarily the old endpoint deadline. The first-crossing theorem permits a generous explicit odd-count budget. A polynomial bound in $L$ for the actual first crossing would eventually fit that budget and yield original-target descent.

The two missing parts remain distinct: establish that the source has a crossing, and place it inside a proved offset budget. A theorem about every word that does cross need not establish the first part. A theorem about a family of formal words need not establish either part for the source.

The inverse alternative remains concrete: provide an explicit unbounded set of parameters for which the candidate's divisibility, actual guards, positivity and strict size conditions all hold. A congruence solvable at every finite precision does not itself identify an ordinary parameter with the required unbounded property. The original [inverse targets](../historical/branch-plans-2026-12-08/inverse-certificates/TARGETS.md) remain available, with the historical branch assignment superseded by the current shared workflow.

Further generic endpoint-lattice optimization is paused. Theorem E18 explains that four eligible rows already generate the entire congruence lattice at fixed position and precision. The reopening condition is a theorem connecting excessive charge on the prescribed orbit to the exceptionally small odd coefficient pair required by the endpoint exclusion. Changing the search algorithm or adding more generators at the same position does not establish that connection.

The other constructive reopening condition is a source-specific occupation bound in one of the exact ledgers of E14 or E15. Choose the ledger first and retain its endpoint, entry, threshold and clock definitions. The older cutoff-nine weight, the full-exposure cutoff-nine weight and the full-exposure all-charge weight cannot be interchanged.

## A standard record for a new result

A theorem or experiment should leave enough information that another researcher can reproduce its meaning without recovering the chat. A compact result record should contain:

- The domain of inputs, including every congruence, ordinary size bound and parameter quantifier.
- The map and clock, the original target, and whether one is absorbing during execution.
- The exact affine or inverse data, and all guards required to identify them with actual iterates.
- The conclusion and its proof status: full ordinary proof, conditional implication with named open premise, bounded experiment, or reconstruction of an earlier claim.
- The residual class or unresolved alternative. If a parameter grows, explain whether the covered fraction, depth or cost changes with it.
- Source files, cited theorem labels, commands run, and the limits of those checks.

For a conditional theorem, write the open premise inside the theorem. For a bounded nonfinding, write the explored clocks, lengths, budgets, parameter ranges and pruning rules in the same record as the outcome. For a uniform certificate family, prove both certificate validity and the source-class coverage. For a proposed contradiction, identify the exact theorem it contradicts and ensure that all of that theorem's hypotheses refer to the same actual source.

The project has repeatedly gained more from identifying a missing transfer than from increasing a finite success percentage. Preserve such negative information as a theorem with a precise scope; it prevents later agents from spending another checkpoint on an already excluded formulation.

## Navigating the complete record

Use the guide's theorem identifiers for the tutorial account. Use the original labels in the inherited result register when comparing with the report. The companion files serve different purposes:

| File | Purpose |
|---|---|
| [collatz_research_guide.md](collatz_research_guide.md) | The complete assembled guide, including all chapters and registers |
| [collatz_research_guide.pdf](collatz_research_guide.pdf) | Typeset reading edition with contents, searchable mathematics and source links |
| [source_index.md](source_index.md) | Every tracked file in the baseline, grouped by component |
| [source_manifest.json](source_manifest.json) | Exact source paths, byte counts, Git blobs and SHA-256 hashes |
| [report_results.md](report_results.md) | Compact inherited statement index by original source and label |
| [report_results.json](report_results.json) | Complete original statement and proof TeX from the compiled report input graph |
| [bibliography_catalogue.json](bibliography_catalogue.json) | Consolidated references with every inherited bibliography variant and its provenance |
| [VERIFICATION.md](VERIFICATION.md) | The checks performed for this guide and their limits |

The catalogue is fixed to the stated main baseline. It does not silently absorb later changes. The complete source register includes old reports, logs and receipts as artifacts; it does not count them as independent discoveries or proofs. Bibliography inclusion likewise does not imply that every external note has been established.

## Build, inspect and reproduce

The guide is assembled from the ordered chapter files in [parts/](parts/). Their relative links are written for the assembled document in this directory. Edit the chapter source, then rebuild the assembled document; editing only the generated Markdown would be lost on the next build.

From the repository root, the guide's documented build is:

    python guide/build.py
    python guide/validate.py

The build prerequisites are:

- Python 3;
- **Pandoc** (required for Markdown assembly and bibliography conversion; the reviewed build used Pandoc 3.1.11.1);
- PyMuPDF for `guide/validate.py`; and
- either Tectonic or a complete LaTeX installation with `latexmk` and the packages listed in [header.tex](header.tex).

A Git checkout containing the pinned baseline is also required because the catalogue builder reads the pinned Git objects. The build regenerates the source and bibliography catalogues, assembles Markdown, and typesets the PDF. The validator checks the guide's links and inventories and verifies that inherited research files were preserved. It is a documentation check, not a new mathematical proof checker.

To inspect only the deterministic catalogues without writing them:

    python guide/catalogue.py --check
    python guide/bibliography.py --check

Each research component retains its own validation instructions. For example, the recursive sufficient-set and sequence-existence READMEs describe their exact control suites. Run the relevant component's checks after modifying its mathematics or checker, rather than interpreting an unrelated suite's success as evidence for the change.

Historical replay is deliberately separate:

    python tools/check_historical.py
    python tools/replay_historical.py --cycle 12

The first command checks archive integrity. The second reconstructs the old layout in a fresh workspace and reruns that cycle's frozen Python driver. Do not run the archived drivers directly inside the historical directory: their original path assumptions and receipts were preserved byte for byte. Neither command rebuilds the external Lean development. Its toolchain, set-theory assumptions and original replay receipts must be consulted separately.

## Branch and checkpoint continuity

Main is the canonical home of merged work. The current policy is one active research branch and one PR to main; it supersedes the earlier automatic stack after the user's branch-consolidation request. The [branch registry](../research_directions/BRANCHES.md) preserves the audit of old branch tips, equivalent patches and imported files.

Parallel researchers should own separate component files on that active branch. The lead owns Git operations, shared guidance and report integration. A checkpoint should contain complete statements, proofs or clearly bounded experiments, a coverage account and a reproducible record. After it is merged, verify its ancestry on main before beginning the next checkpoint. Preserve published commits and historical records.

If a session ends, leave the exact open obligation, the source snapshot, the current branch and the completed work in CONTINUATION.md. The next researcher should be able to answer three questions immediately: what is proved, what source-specific premise remains unproved, and what result would make the next checkpoint mathematically stronger.
