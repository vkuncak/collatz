# Collatz research report

Current edition: **8 December 2026 — source cofactors and an arithmetic certificate**, **454 pages**.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Resume from the current checkpoint](../CONTINUATION.md).
- [Read the frozen cofactor component](../research_directions/source-cofactor-relations-2026-12-08/README.md).
- [Inspect build, preservation and verification](report_validation.json).

The new chapter proves an exact description of consecutive source
cofactors and a sufficient arithmetic rejection certificate. It also
proves that a short guarded window removes every odd common divisor
from the endpoint lattice when all intermediate endpoints are included.

**The prescribed-source charge upper bound remains unproved.** The
remaining step is to show that excessive actual charge, under the full
retained endpoint contract, forces a combination whose reduced height
and retained dyadic precision meet the rejection criterion. Neither
lattice stabilization nor the certificate itself proves that existence.

## Main results

| Result | Proved conclusion | Scope |
|---|---|---|
| Exact shifted transport | M_i=C_i-2^(S_i+7) and X_i=e_i-1/Gamma_i have an exact complete-word drift determined by T_G=3^k+B_G-2^V. | The actual guarded base exhibits both drift signs. |
| First-departure precision | T_G=0 exactly for all-two words; otherwise its valuation is fixed by the first departure from two. | Actual incoming bits are constrained, but their frequency is not bounded. |
| Neutral residence and reduced height | A guarded neutral run has at most 24 valuations from slack nine, or 16 from slack six. In the heavy-carry range, a nonneutral complete cutoff-nine ratio retains a large reduced denominator. | The neutral ratio is one and must be treated separately. Neither result bounds the number of charged blocks. |
| Exact elimination and coefficient lattice | Formal cofactor cancellation also removes the source power. Surviving pairs have D=A M_a+Q g z. | Separate source data and numerical cancellation remain possible; the identity-only limitation is not a general impossibility result. |
| Guarded-window gcd | A 25-step guarded window from slack at most nine has total at most 49 and contains a valuation one. All intermediate rows then have gcd exactly a power of two; after a complete charged block, 17 steps and total 33 suffice. | The integer lattice stabilizes, while later rows can carry stronger dyadic precision. Sparse rows and the terminal window have explicit exceptions. |
| Sufficient arithmetic certificate | Every selected-guard actual combination with odd A satisfies B < 1672036692832000 H(r+2), for its guaranteed coefficient-minimum precision B and reduced bit height H. | Exact zero is handled separately. Excessive charge has not been shown to force a violating combination. |

The original source, target N=2^L-1, shortcut clock, prefix, coefficients,
horizon and guard meanings are unchanged. Guards through q do not imply
a guard at q+1 or the full future critical endpoint. The sufficient
alternatives **W_(<=7)<=1500m** and **W_(<=9)<=2100m** remain open under
their respective ledgers. Their charged classes differ. Other bands,
totals, parameter classes, actual crossing and universal coverage remain
separate obligations.

## Reading route

| Topic | Compiled location | Source |
|---|---|---|
| Current summary | Section 1.1, p. 10 | [introduction.tex](sections/introduction.tex) |
| Retained contract and shifted transport | Section 12.1, pp. 123–124 | [cofactor_potential.tex](sections/cofactor_potential.tex) |
| Exact precision and neutral residence | Results 12.1–12.2, p. 124 | [cofactor_potential.tex](sections/cofactor_potential.tex) |
| Reduced-height dichotomy | Section 12.2, Theorem 12.3, p. 125 | [cofactor_potential.tex](sections/cofactor_potential.tex) |
| Potential controls and their source limitations | Section 12.3, pp. 125–126 | [cofactor_potential.tex](sections/cofactor_potential.tex) |
| Formal elimination and the surviving lattice | Section 12.4, pp. 126–128; results 12.4–12.5 | [cofactor_elimination.tex](sections/cofactor_elimination.tex) |
| Guarded-window gcd and later precision | Section 12.5, pp. 128–129 | [cofactor_odd_gcd.tex](sections/cofactor_odd_gcd.tex) |
| Explicit arithmetic certificate and zero case | Section 12.6, pp. 129–131; results 12.6–12.7 | [cofactor_certificate.tex](sections/cofactor_certificate.tex) |
| Remaining source implication | Section 12.7, p. 131 | [cofactor_progress.tex](sections/cofactor_progress.tex) |
| Current reassessment | Section 46, p. 326 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Current evidence and primary-source review | Appendix G.2, pp. 369–370 | [evidence.tex](sections/evidence.tex) |

The prior source-bit and cutoff results remain in Sections 10–11.
All earlier research and conditional targets retain their original scopes.

## Proof, review and verification

The new component records **116,455 primary exact controls**:
15,345 dynamics, 10,025 elimination, 5,936 certificate and 85,149
bounded-window controls. Separate independent review controls total
**26,901**, with 37 review input-hash bindings. Repeated runs are not
counted again. Ordinary proofs establish uniform claims; finite controls
check formulas, examples and essential hypotheses.

The lead and a separate reader directly inspected printed pages 241–242
of Yu's original paper for the current substitution. Four repository
bindings and the downloaded PDF hash record this focused primary-source
check. It is not a full-paper proof audit or external peer review, and
the separate inherited Rhin limitation is unchanged.

All **948** preceding source hashes are preserved. The 32-file component
gives **980 frozen sources** and **378 cited paths**, pinned to
**cba54f8743c93f79a779454a1b716afacc4784ce**. Every source is compared
with its committed blob, and every cited source URL occurs in the PDF.
All **1,392 prior labels**, **411 statement environments** and **390 proof
environments** are preserved. The 188 formal-artifact hashes, 11 historical
receipts and 464 recorded declarations retain their historical scope.

All four new mathematical fragments are byte-identical to their frozen
sources. Every new chapter page, **pp. 123–131**, and selected changed or
surrounding pages were directly viewed as final renders: **23 distinct
pages**. No clipping or overlap was found. The two inherited underfull
paragraphs on pp. 32 and 74 remain readable; there are no overfull boxes
or unresolved references. The entire 454-page PDF was not reinspected.

No historical research suite, Lean proof replay, full nonbase trajectory,
source-count theorem or Collatz proof is claimed. Only the actual
manageable base is fully materialized; formal, free-phase and altered-source
controls have separate stated meanings.

## Build and check

From the repository root:

    bash research_report/build.sh
    python research_report/check_sources.py
    python tools/check_historical.py
    python research_directions/source-cofactor-relations-2026-12-08/validate.py

PDF SHA-256:

    be9373420442cca67045ded0d503aa054dd69e19e47f470ff241d1215c74b28c

The validation record separates the actual build, mathematical controls,
source and proof preservation, and direct rendered-page inspection.

## Preserved edition and publication order

The preceding **443-page** edition remains at
[its published checkpoint](https://github.com/vkuncak/collatz/blob/6146085ec1b70d95f1de7d68700fbf9e4b517b67/research_report/collatz_ordinal_report.pdf),
SHA-256:

    24266189d2af9424b7f100baa9e8590b63f977a80fb435b85873ab371e1f5036

Its [README](history/README-2026-12-08-source-cutoff.md),
[source manifest](history/source_manifest-2026-12-08-source-cutoff.json)
and [validation record](history/report_validation-2026-12-08-source-cutoff.json)
are archived byte for byte. Earlier editions and their original metadata
remain in Git history and the history directory.

PRs [#36](https://github.com/vkuncak/collatz/pull/36) and
[#37](https://github.com/vkuncak/collatz/pull/37) have merged. This
checkpoint was based on PR #37's exact published head. After its
ancestry was verified in fetched main, the next PR targets main.
The [branch registry](../research_directions/BRANCHES.md) records exact
dependencies and ongoing ownership.

The 150-file historical relocation archive and the separate four-file
branch-plan import are unchanged. The retired root research_overview/
and output/ directories have no report dependency.
[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md)
record the current integration before preserved earlier reviews.
