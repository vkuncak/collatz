# Collatz research report

Current edition: **8 December 2026 — source arithmetic and entry-cutoff bounds**, **443 pages**.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Resume from the exact checkpoint](../CONTINUATION.md).
- [Source-bit checkpoint](../research_directions/source-bit-forcing-2026-12-08/README.md).
- [Entry-cutoff checkpoint](../research_directions/entry-cutoff-envelope-2026-12-08/README.md).
- [Build, preservation and verification record](report_validation.json).

The carry upper bound now leaves two sufficient prescribed-source budgets:
**W_(<=7)<=1500m**, or **W_(<=9)<=2100m** under their respective ledgers
and the full retained strict-loss endpoint contract. Sufficient unweighted
counts are `67 B_(<=7)<=m` and `48 B_(<=9)<=m`. **Neither source budget
is proved.** The depth-nine class contains more anchors, so these are
alternative targets, not a pointwise comparison of their numerical constants.

Exact source curvature gives explicit short-word inverse lifts. A separate
source repetition argument excludes every member of the earlier marked
formal family by its common long initial valuation-three run. Neither
result bounds arbitrary accumulated shallow-entry charge. Other bands,
totals, source classes, actual crossing and universal certificate coverage
remain separate obligations.

## What changed

The prescribed source, original target N=2^L-1, shortcut clock, horizon,
guards, coefficients, critical total and no-suffix central band retain
their meanings. Guards through q do not supply a guard at q+1 or the
future critical central endpoint.

| Result | Proved conclusion | Limit |
|---|---|---|
| First-block variation credit | The first stop credits unused downward variation and yields the depth-seven 1500m sufficient budget, with threshold m>=147377. | The source budget remains open; the small boundary is a combined term, not a separate first-carry bound. |
| Exact source curvature | The normalized source has optimal affine precision on every cylinder and a common 55-bit slope. | Precision-doubling stage counts are not a low-bit-cost method for the enormous nonbase precision. |
| Complete-word inverse lifts | A formula gives every short refinement, including terminal oddness and the complete incoming state. | A zero lift re-expresses the word congruence and is not an occurrence bound. |
| Marked-family source exclusion | The common early valuation-three ramp violates the inherited source repetition estimate for every nonbase parameter. | More complicated initial segments and arbitrary first-overweight prefixes are not excluded. |
| General-cutoff optimization | The scalar maximum lies at a short or long endpoint; shared-phase compensation gives the depth-nine 2100m target, with threshold m>=658614. | Both sufficient source premises remain unproved. |
| Complete-word envelope | At cutoff nine, 130 internal words give at most 910 complete words and at most 16 new bits when the crossing is guarded. | This is a coarse envelope, not an exact grammar or source count; the unguarded last crossing is separate. |
| Exact endpoint scope | The source task can retain the exact last charge and restrict to prefixes whose actual continuations satisfy the full endpoint contract. | Formal suffix-interval intersection is necessary, not sufficient for source realization. |
| Direct late-word height | Heavy completed charge forces the direct cofactor target to have logarithmic height proportional to the incoming valuation sum. | This is a limitation of that direct target, not a general impossibility theorem. |

## Reading route

| Topic | Compiled location | Source |
|---|---|---|
| Current summary | Section 1.1, p. 10 | [introduction.tex](sections/introduction.tex) |
| Source-bit contract and first-block credit | Sections 10–10.2, pp. 108–110; results 10.1–10.5 | [first_block_credit.tex](sections/first_block_credit.tex) |
| Curvature, common slope and inverse lifts | Section 10.3, pp. 111–113; results 10.6–10.10 | [source_curvature.tex](sections/source_curvature.tex) |
| Actual marked-family exclusion | Section 10.4, pp. 114–115; results 10.11–10.13 | [source_ramp_exclusion.tex](sections/source_ramp_exclusion.tex) |
| Exact final charge and source quantifiers | Sections 10.5–10.6, pp. 115–116 | [source_bit_progress.tex](sections/source_bit_progress.tex) |
| Cutoff envelope and phase compensation | Sections 11–11.2, pp. 116–118; results 11.1–11.4 | [cutoff_envelope.tex](sections/cutoff_envelope.tex) |
| Local vocabulary and endpoint-filtered source task | Sections 11.3–11.4, pp. 119–120 | [cutoff_source_task.tex](sections/cutoff_source_task.tex) |
| Accumulated charge and direct cofactor height | Section 11.5, p. 121; results 11.5–11.6 | [cutoff_source_task.tex](sections/cutoff_source_task.tex) |
| Strategic reassessment | Section 45, p. 316 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Current evidence | Appendix G.2, p. 359 | [evidence.tex](sections/evidence.tex) |

Earlier research remains in its original mathematical scope. Section 9
preserves the bounded-entry theorem and its historical 512m target; the
new first-block credit changes the sufficient target in Section 10.

## Proof, review and verification

The source-bit checkpoint records **97,946 primary exact controls**
(10,322 arithmetic, 19,776 dynamics, 67,848 strategy). The cutoff checkpoint
adds **42,842** (36,873 cutoff, 5,969 arithmetic). The combined primary total
is **140,788**. Separate independent internal review controls total **17,629**
(236 and 17,393), with 47 combined input-hash bindings. Repeated runs are
not counted again. Complete ordinary proofs establish uniform claims;
finite controls check formulas, edge cases and stated examples.

All **900** preceding report source hashes are preserved. The two new
components add 48 files, giving **948 frozen sources** and **368 cited
paths**, pinned to **77de963bcc4f64dda544eea515426620cfcf52a3**. Every source
is checked against that committed snapshot and every cited source URL is
present in the PDF. All **1,353 earlier labels**, **392 statement blocks**
and **371 proof environments** are preserved. The **188** formal-artifact
hashes, 11 historical receipts and 464 recorded declarations are unchanged.

Five mathematical fragments are transcribed from frozen components.
Three source-locator strings were moved outside the source-path macro,
and one cofactor symbol received missing math delimiters. The audit
records each exact presentation adjustment; mathematical statements
and frozen component files are unchanged.

Every new chapter page, **pp. 108–121**, and selected changed/context pages
were directly inspected as final rendered images: **28 distinct pages**.
There is no visible clipping or overlap. The two inherited underfull
paragraphs on pp. 31 and 73 remain readable; there are no overfull boxes
or unresolved references. The entire 443-page PDF was not reinspected.
No historical suite, Lean replay, external peer review or nonbase full
trajectory is claimed. Inherited external dependencies and the Rhin
source-access limitation retain their existing scope.

## Build and check

From the repository root:

    bash research_report/build.sh
    python research_report/check_sources.py
    python tools/check_historical.py
    python research_directions/source-bit-forcing-2026-12-08/validate.py
    python research_directions/entry-cutoff-envelope-2026-12-08/validate.py

The PDF SHA-256 is

    24266189d2af9424b7f100baa9e8590b63f977a80fb435b85873ab371e1f5036

Build intermediates remain in the ignored build directory. The validation
record separates mathematical checks, preservation, source URLs and actual
rendered-page inspection.

## Preserved edition and stacked publication

The preceding **430-page** report remains at
[its integration commit](https://github.com/vkuncak/collatz/blob/6dd2c79f97bd6cc985b8e41a6120b04640120529/research_report/collatz_ordinal_report.pdf),
SHA-256

    d523b5aa6da9a2694d3765aea4df6c9f8f05c2e8e3790992368fb7954681218c

Its [README](history/README-2026-12-08-bounded-entry.md),
[source manifest](history/source_manifest-2026-12-08-bounded-entry.json)
and [validation record](history/report_validation-2026-12-08-bounded-entry.json)
are archived byte for byte. Earlier editions remain in Git history and
the history directory; archived links retain their original context.

Main is canonical. [PR #36](https://github.com/vkuncak/collatz/pull/36)
contains the first new research checkpoint and is now merged. This report
and the cutoff component were based on its exact published head and now
target main, whose ancestry was verified after the merge. The
[branch registry](../research_directions/BRANCHES.md) records dependencies,
ownership and intended merge order. The 150-file relocation ledger and
the separate four-file branch-plan archive remain intact; the retired
root research_overview/ and output/ have no report dependency.

[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md)
record this integration before preserved earlier entries.
