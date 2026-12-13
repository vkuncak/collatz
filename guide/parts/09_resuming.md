# Resuming the research

## The current state of the proof

Collatz remains open. The sufficient-set induction of S2 still needs a valid reduction for each nonbase member. A smaller positive source outside $S$ is useful for ordinary induction, but cannot be substituted in S2. The [research log](../CONTINUATION.md) records the branch and any developments since this edition. [Publication details](PUBLICATION.md) separate the mathematics, the report and the guide.

## The next pointwise problem

For the ordinal question in S59–S62, try bounding missed decreases of a concrete tuple along the marked returns. A bound by any primitive recursive function of the initial state would suffice if established on every marked start. Restricting to the separated set in S61 requires a separate no-cycle theorem. Do not impose freshness on that set. Each selected state was reached by a smaller source. See [the quantifiers and comparison](../research_directions/optimal-prefixes-2026-12-13/TUPLES.md).

For inverse competition start with [the horizon proof](../research_directions/optimal-prefixes-2026-12-13/README.md) and S55. The comparison is at equal endpoint and balance. The winning time can come from a higher start. The same test covers a cycle traversed arbitrarily often.

The next question is how to certify a shorter rival when the two words differ in many places. Work backwards from one endpoint, keeping the exact ternary divisibility and the remaining balance. Try bounding the least possible odd count for **all** continuations of a partial reverse path together. Compare any proposed pruning rule against [the one-mismatch classification](../research_directions/optimal-prefixes-2026-12-13/EDIT.md) and the known positive mergers. A late merger on a nonrepeating trajectory may require arbitrarily many edits by S58. Raising a fixed edit cutoff will keep encountering a finite horizon.

Two checks matter before scaling a calculation. S56 realizes any prescribed pattern past the input bits. D24 leaves the exponential rate unchanged even with both minima at every prefix. A useful new restriction must control a specified start. For D25, an upper bound of zero qualifying entries in a test range would remove potential rivals there. Producing a rival needs an existence argument.

Three earlier directions now have sharper tests. S47 and D20 show how much a terminating start can imitate. R10 excludes ranks using fixed digit counts even with valuations. D21 rules out long cycle words close to the mechanical control. The [Lean inventory](../lean/README.md#sequences-and-record-predecessors) and [Part XI](../research_report/README.md) distinguish the formal and written portions. The next useful representation should keep the order of widely separated digits, for example by tracking the actual ternary carries of successive inverse comparisons.

The [shifted runs](../research_directions/shifted-runs-2026-12-12/README.md) give a test for a proposed argument. Can it handle growth spread among short runs after the initial binary digits of a specified source are exhausted? The [finite stress family](../research_directions/shifted-runs-2026-12-12/SPREAD.md) shows why low complexity cannot simply be assumed. Preserve the source and its elapsed shortcut time when changing clocks.

For finite verification, use the [short timing comparison](../research_directions/certified-prefix-2026-12-12/COST.md) and the existing interval receipt. The next change worth testing is a proof of the entry state for grouped lookahead. Count the extra classes settled and the cost of certifying one block before scaling the computation.

For the least failure in numerical order, start with [the remaining classes of S37](../research_directions/three-halvings-2026-12-12/JOINT.md). Keep $x=8u$ as the size threshold and follow the trajectory beyond $z_0$. Carry the actual $r,w$ into the next odd run. The companions $z_{i-1}=9z_i+2$ have [six explicit comparisons](../research_directions/three-halvings-2026-12-12/COMPANIONS.md). A second long odd run can delay even unequal-time meetings. Record the unhandled classes after each comparison.

For the compressed map, use S40–S42. A source in $H$ is already unique within $83\bmod128$ for its image. Follow the actual next steps instead of seeking another source of that image within the same class. Write $j=128m+83$, compute $f=F(j)$ by S41, and keep the initial threshold $j$. Can one reach a smaller retained representative after the next nondecreasing step, or identify the exact obstruction? For any such rule, control arbitrarily long stretches of descent between replacements.

For induction in the adaptive set, follow S34. Where $x\equiv227\bmod4096$ use [the second partner](../research_directions/adjacent-runs-2026-12-12/PARTNERS.md) with unequal clocks 12 and 5. Retain the actual classes where both the original six-step comparison and this new one fail. An earlier source in $S$ suffices for S36, but here it also needs an adaptive history.

The [image estimate](../research_directions/sparse-descent-2026-12-12/IMAGES.md) yields a computable sieve for mergers with earlier sources in any decidable family. A small image can still contain an exceptional point. Always record what happens to each surviving class.

D18 handles slowly growing moduli. D19 reaches a polynomial in the bit length on the thinner progressions of S34 and estimates relative timing for the companions of S37 under the [stated size conditions](../research_directions/adjacent-runs-2026-12-12/RECORDS.md). A pointwise proof must still deal with every exceptional input.

## The previous stress progression

For $v_3(x-20)=17$ with actual prefix $(111100)^h0000011$, $h\ge15$, keep the exact coordinates of S19. S26 rules out every deadline depending on $h$ alone. S27 supplies $p=(9x-103)/16$, and S28 handles $1^n00$ after the exit. The next test is $1^n01$ for the **actual** remaining parameter $k$.

1. Recover $k$ from $x$ and keep its inherited constraints. Preserve the original target $x$, both clocks and the precise odd run length.
2. Permit ordinary intersection of $k,9k+2$ at different times or exhibit a different smaller member of $S$. Requiring equal tail clocks can fail even for convergent trajectories.
3. Apply S24 to every eligible prefix when arguing about a least counterexample. If a proof uses a convergence cutoff, identify its source and its exact role.
4. Record the remaining classes after each rule. A complete recursive solution also needs total transitions, valid leaves and termination for each ordinary source, as in S23 and R9.

Extending the claim to **every** positive $k$ would be equivalent to Collatz by S29. A proof restricted to the inherited $k$ would close one branch. The remaining members of $S$ would still require coverage.

## What the statistical results settle

Theorems D12–D13 prove (6.11) with an exponential bound on the relative exception. The earlier obstruction D7 remains valid for the specific ambient transfer it analyzed. A new argument on the exceptional parameters must work when averaging over the interval is unavailable. Improving the rate alone leaves the same logical gap.

## What to try on a Mersenne exception

Theorems E24–E26 give usable reductions, including gap one on a density-one subset of the residual sequence. E29 constructs simultaneous delays for **all** smaller exponents. A new comparison should allow a source-dependent clock or another smaller source. E27 and E28 are necessary conditions, with ineffective thresholds. Do not assume that high factor complexity forces descent.

Keep generic endpoint lattice optimization paused unless an argument connects excessive charge on the actual orbit to the required tiny odd pair. A direct descent proof below the original source or an exact smaller-source certificate can instead bypass that endpoint. The older quantitative alternatives remain in Chapter 5.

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
| [source_index.md](source_index.md) | Every baseline file outside the guide, grouped by component |
| [source_manifest.json](source_manifest.json) | Exact source paths, byte counts, Git blobs and SHA-256 hashes |
| [report_results.md](report_results.md) | Compact inherited statement index by original source and label |
| [report_results.json](report_results.json) | Complete original statement and proof TeX from the compiled report input graph |
| [bibliography_catalogue.json](bibliography_catalogue.json) | Consolidated references with every inherited bibliography variant and its provenance |
| [VERIFICATION.md](VERIFICATION.md) | The checks performed for this guide and their limits |

The catalogue is fixed to the report checkpoint outside the guide directory. It does not silently absorb later changes. The complete source register includes old reports, logs and receipts as artifacts; it does not count them as independent discoveries or proofs. Bibliography inclusion likewise does not imply that every external note has been established.

## Build, inspect and reproduce

The guide is assembled from the ordered chapter files in [parts/](parts/). Their relative links are written for the assembled document in this directory. Edit the chapter source, then rebuild the assembled document; editing only the generated Markdown would be lost on the next build.

From the repository root, the guide's documented build is:

    python3 guide/build.py
    python3 guide/validate.py

The build prerequisites are:

- Python 3;
- **Pandoc** (required for Markdown assembly and bibliography conversion; the reviewed build used Pandoc 3.1.11.1);
- PyMuPDF for `guide/validate.py`; and
- either Tectonic or a complete LaTeX installation with `latexmk` and the packages listed in [header.tex](header.tex).

A Git checkout containing the pinned baseline is also required because the catalogue builder reads the pinned Git objects. The build regenerates the source and bibliography catalogues, assembles Markdown, and typesets the PDF. The validator checks the guide's links and inventories and verifies that inherited research files were preserved. It is a documentation check, not a new mathematical proof checker.

To inspect only the deterministic catalogues without writing them:

    python3 guide/catalogue.py --check
    python3 guide/bibliography.py --check

For the executable cycle map of Theorem S30 and the reductions of S36–S42, use the [pinned Lean project](../lean/README.md). The following commands build the library, run examples, print the axiom audit and replay the 51 project modules.

    cd lean
    lake build Collatz Collatz.Sparse Collatz.BinaryCount
    lake build Collatz.PeriodicBounds Collatz.FourHalves
    lake build Collatz.ThreeHalves Collatz.Retained
    lake build Collatz.SingleClass
    lake env lean Check.lean
    lake env lean CheckSparse.lean
    lake env lean CheckModification.lean
    lake env lean CheckAdjacent.lean
    lake env lean CheckThree.lean
    lake env lean CheckOdd.lean
    lake env leanchecker -v Collatz
    cd ..

Each research component retains its own validation instructions. For example, the recursive sufficient-set and sequence-existence READMEs describe their exact control suites. Run the relevant component's checks after modifying its mathematics or checker, rather than interpreting an unrelated suite's success as evidence for the change.

Historical replay is deliberately separate:

    python3 tools/check_historical.py
    python3 tools/replay_historical.py --cycle 12

The first command checks archive integrity. The second reconstructs the old layout in a fresh workspace and reruns that cycle's frozen Python driver. Do not run the archived drivers directly inside the historical directory: their original path assumptions and receipts were preserved byte for byte. Neither command rebuilds the external Lean development. Its toolchain, set-theory assumptions and original replay receipts must be consulted separately.

## Branch and checkpoint continuity

Use one active branch and one PR to main. The [branch registry](../research_directions/BRANCHES.md) records the earlier consolidation. The lead handles Git and shared documentation. Parallel contributors own separate files.

Record the branch, source snapshot, proofs, scope of experiments and open obligations in [the continuation log](../CONTINUATION.md). Preserve published commits and historical records. After a merge, verify ancestry on main before continuing.
