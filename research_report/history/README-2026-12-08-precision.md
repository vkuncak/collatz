# Collatz research report

Current edition: **8 December 2026 — precision-preserving relations and odd-coefficient height**, **461 pages**.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Resume from the current checkpoint](../CONTINUATION.md).
- [Read the frozen precision component](../research_directions/precision-constrained-lattice-2026-12-08/README.md).
- [Inspect build, preservation and verification](report_validation.json).

The new chapter proves that four suitably weighted endpoint rows generate
exactly the source congruence lattice at a specified binary precision.
It supplies a constructive converse and shows that odd-factor reduction
can preserve that precision through a new representation. The remaining
small-height question is therefore exact.

**The prescribed-source charge upper bound remains unproved.** Generic
odd-residue geometry has a sharp height limitation, but its extremal
residue is not an actual high-charge source example at the retained scale.
The missing implication must use actual source or endpoint information
to force a sufficiently small odd pair, or establish another sufficient
upper bound.

## Main results

| Result | Proved conclusion | Scope |
|---|---|---|
| Exact precision lattice | With a suitably placed valuation one, weighted rows generate exactly `D+E_0 A == 0 mod 2^B`, of index `2^B`; four rows suffice. | Includes the incoming endpoint and requires the stated precision range. Coefficient size is not bounded. |
| Odd reduction and height equivalence | Every reduced odd pair in that congruence has a precision-preserving coefficient representation. | The precise small-height selection problem remains unsolved from charge. |
| Sharp odd-pair geometry | For B>=3, every odd residue has a primitive odd pair of norm at most `2^(B-2)+1`; the bound is attained, with minimum bit height B-1. | The extremal free residue is explicitly separated from the actual shallow source scale. |
| Ordinary short vectors | Pigeonholing gives explicit coordinate bounds, parity effects and precision loss. Its exponential expression is nonzero under the original source cut. | Generic geometry does not supply the much smaller height required by the arithmetic certificate. |
| Eligibility and direct certificate | A violation at the ledger's applicability scale supplies early anchors. Capped odd-pair source congruences obey `B < 1672036692832000 H(r+2)`. | The explicit cap `B<=S_q+8` handles exact zero; a violating small pair has not been produced from heavy charge. |
| Fixed odd source divisor | The source progression supplies an exact additional transported odd-modulus class. Its full-height-strip relaxation still has more than `L_j^2` representatives for j>=2. | This limits the stated capacity argument only; narrow endpoint intervals and growing or combined moduli remain open. |

The source, original target, clock, prefix, full cofactor and horizon are
unchanged. The next source task retains the full future feasible critical
endpoint case and exact final truncated charge. Guards through q imply
neither that future contract nor a guard at q+1. The sufficient alternatives
**W_(<=7)<=1500m** and **W_(<=9)<=2100m** still concern different classes
and remain unproved. Other bands, parameter classes, crossing and universal
coverage are separate obligations.

## Reading route

| Topic | Compiled location | Source |
|---|---|---|
| Current summary | Section 1.1, p. 10 | [introduction.tex](sections/introduction.tex) |
| Retained contract | Section 13, pp. 131–132 | [precision_progress.tex](sections/precision_progress.tex) |
| Exact four-row lattice | Section 13.1, Theorem 13.1, pp. 132–133 | [precision_lattice.tex](sections/precision_lattice.tex) |
| Short vectors, odd norm and nonvanishing | Section 13.2, results 13.2–13.4, pp. 133–135 | [precision_geometry.tex](sections/precision_geometry.tex) |
| Eligible anchors | Section 13.3, Lemma 13.5, p. 135 | [precision_selection.tex](sections/precision_selection.tex) |
| Direct pair certificate and missing selection | Section 13.4, Proposition 13.6, pp. 135–136 | [precision_selection.tex](sections/precision_selection.tex) |
| Fixed odd divisor and limited capacity route | Section 13.5, pp. 136–137 | [precision_progress.tex](sections/precision_progress.tex) |
| Remaining source implication | Section 13.6, p. 137 | [precision_progress.tex](sections/precision_progress.tex) |
| Current reassessment | Section 47, pp. 332–333 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Evidence and verification scope | Appendix G.2, pp. 375–376 | [evidence.tex](sections/evidence.tex) |

Earlier source-bit, cutoff and cofactor chapters remain in Sections 10–12,
with their original hypotheses, conditional conclusions and proof status.

## Proof, review and verification

The new component records **15,076 primary exact controls**: 12,852 for
the precision lattice and 2,224 for geometry. Its separate independent
reviews have **970 controls** and **40 input bindings**, including the
lead's proof-only source-divisor review. Uniform claims follow from the
written proofs. Canonical reruns and hash checks are not additional
mathematical samples.

All **980** preceding source hashes are preserved. The 30-file component
gives **1,010 frozen sources** and **386 cited source paths**, pinned to
**7a4acf164a739e90bd93ccad589becfc690bde44**. Every source is compared
with its committed blob, and every cited source URL occurs in the PDF.
All **1,410 prior labels**, **418 statement environments** and **397 proof
environments** are preserved. The historical 188 formal-artifact hashes,
11 receipts and 464 recorded declarations retain their original scope.

Two new mathematical fragments are byte-identical to their frozen
sources. The lattice fragment has two documented report-only changes:
its long numerical threshold is displayed, and the rational-approximation
wording explicitly bounds denominator u and integer residual v. This
clarification does not assert a bound on the approximant numerator z.
The exact formulas, theorem and proof are unchanged; all frozen sources
remain untouched.

Direct image review covers every new chapter page, **pp. 131–137**, and
selected changed/context pages: **21 distinct pages**. After the final
wording pass, the three changed renders (4, 131 and 133) were reopened;
the other 18 final renders were verified byte-identical to the images
already directly reviewed. No clipping or overlap remains. The two
inherited underfull paragraphs on pp. 32 and 74 remain readable, with
no overfull boxes or unresolved references. The full 461-page report
was not visually reinspected.

The prior focused inspection of Yu's introductory theorem is inherited;
this checkpoint makes no new external-paper inspection claim. No full
nonbase trajectory, historical-suite or Lean replay, external peer review,
source occupation theorem or Collatz proof is claimed.

## Build and check

From the repository root:

```sh
bash research_report/build.sh
python research_report/check_sources.py
python tools/check_historical.py
python research_directions/precision-constrained-lattice-2026-12-08/validate.py
```

PDF SHA-256:

```text
9c6d2e8b192f5fe74b31a575b1683da5db8a58e029bfa8ecec29aff799694c8a
```

## Preserved edition and publication order

The preceding **454-page** report remains at
[its published checkpoint](https://github.com/vkuncak/collatz/blob/0e3e9c06777035cccd206d6218cc34d20705dec0/research_report/collatz_ordinal_report.pdf),
SHA-256 `be9373420442cca67045ded0d503aa054dd69e19e47f470ff241d1215c74b28c`.
Its [README](history/README-2026-12-08-source-cofactor.md),
[source manifest](history/source_manifest-2026-12-08-source-cofactor.json)
and [validation record](history/report_validation-2026-12-08-source-cofactor.json)
are archived byte for byte. Older editions and mathematical components
remain preserved.

The precision checkpoint is based on the exact verified head of
[PR #38](https://github.com/vkuncak/collatz/pull/38). The
[branch registry](../research_directions/BRANCHES.md) records current
PR dependencies and merge order. No published branch is force-pushed
or remotely merged by this report integration.
