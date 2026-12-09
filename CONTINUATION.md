# Consolidated continuation checkpoint

Date: **8 December 2026 — branch consolidation and sequence-existence review**.

## Where to continue

**Use `integration/consolidated-research-2026-12-08` for the current
consolidation.** Main is the canonical home once its PR is merged.
The consolidation and research supplement are published in
[PR #44](https://github.com/vkuncak/collatz/pull/44), targeting main.
Its initial verified research head is
`4049b4e970a6a492b73863a1bfcc632018cf68db`; subsequent publication
metadata commits stay on the same branch.
The user's latest request to consolidate work supersedes the automatic
creation of another stacked checkpoint branch.

| Reference | Exact commit | Status |
|---|---|---|
| Fetched main baseline | `48d96a493c08018ba1cd3fdc7e0f92150a0c2901` | Contains merged PRs #42 and #43, including their original published heads. |
| Residual report checkpoint, PR #42 | `77fb8e8bf4b5afd451cbbc730577e7c3199c565e` | Already in main; 484-page report. |
| Recursive mathematics, PR #43 | `36ef13203352be50d39c719149737ad2f9b93442` | Already in main; complete recursive construction and exact coverage limits. |
| Latest annulus continuation | `5ae2173839d11f38928b01261a225ab634b884cd` | The only substantive unmerged continuation at the audit; imported intact. |
| Consolidation merge | `0c3ee04fe796841eb12fa1d7d6a7627ba2095079` | Joins current main and the annulus continuation without conflicts or rewriting either history. |

The live remote inventory contained main, the annulus continuation and
six older branches. The older branches have no unaccounted work: two
are ancestors of main, two have equivalent patches whose 21 files
remain identical, and two contain only four planning notes already
preserved byte for byte in the archive. See the
[branch map](research_directions/BRANCHES.md) and
[consolidation evidence](historical/branch-consolidation-2026-12-08/README.md).
Remote historical references are retained. Their existence does not
indicate an outstanding merge obligation.

## Current research objective

The goal remains a proof of Collatz with every universal implication
accounted for. The main route is induction within
`S={x>0:x=20 modulo 27}`. Each nonbase source must reach one or merge
with a strictly smaller **member of S**. The inherited Monks theorem
places every divergent positive orbit and nontrivial positive cycle in
S. It does not supply the smaller-source ordering.

The current exact stress class is

\[
v_3(x-20)=17,\qquad
\text{initial word }(111100)^h0000011,\qquad h\ge15.
\]

Every h has two nonempty CRT progressions with these conditions.
Their prescribed prefix stays above the original input through time
6h+7. That finite-prefix property is not nonconvergence.

## Completed work now in one source tree

| Component | Established result | Remaining obligation |
|---|---|---|
| [Sufficient-set mergers](research_directions/sufficient-set-mergers-2026-12-08/README.md) | Exact S-induction bridge, dyadic normalization, one-sixth family, additional endpoint mergers and expanding cylinders. | Universal smaller-S merger coverage. |
| [Residual families](research_directions/sufficient-set-residuals-2026-12-08/README.md) | Unbounded inverse family, a descending refinement for each of 63 exit words, and scoped certificate-length barriers. | Coverage of the remaining source classes; a permitted even continuation is not forced. |
| [Recursive families](research_directions/recursive-sufficient-set-2026-12-08/README.md) | Selected smaller ancestors at every ternary depth. The full eligible constructor reduces to one test at the input's exact depth and misses the entire exact annulus 17. | Other forward or two-arm certificates on the failed inputs. Shorter runs outside the stated budget are not universally excluded. |
| [Annulus forward calibration](research_directions/annulus-forward-mergers-2026-12-08/README.md) | Six least-source returns at h=15,16,53 and six proved infinite progression extensions. | A rule uniform in h and coverage of the complementary refinements. |
| [Generalized certificates and literature](research_directions/sequence-existence-literature-2026-12-08/README.md) | Complete solution arithmetic for fixed word pairs; exact repeated-block/exit coordinates; primary-source review of ancestor languages, complete covers and termination methods. | An unbounded word family or a complete guarded resolver for the remaining sources. |
| [Preserved endpoint work](research_directions/endpoint-height-selection-2026-12-08/README.md) | Conditional full-exposure criteria and precise height limitations. | Actual-source charge bounds and the charge-to-small-pair implication. |

The six forward sample clocks are 120, 128, 117, 123, 397, 460. Their
extensions fix 14–135 additional binary digits. These are forward
returns with an empty target arm, not a new genuine two-arm family.
The exact source, target, words, guards and coefficients are preserved
in the component receipt.

A complete system with finitely many convergent bases cannot consist
only of smaller direct ancestors: it would put all of S into finitely
many finite base orbits. Forward reductions or genuine two-arm mergers
must enter such a system. An infinite independently proved base family
is outside that obstruction.

## Latest generalization and literature result

The fixed-word compiler now solves the full two-arm equation on S and
returns all positive, strictly ordered solutions as an arithmetic
progression with an interval or ray of parameters. It reconstructs all
six inherited calibrations. This is completeness for the supplied
words, not completeness over every possible word.

For the current stress class, write `q=(17x+65)/64^h=81r`. The original
source and exit are exactly

\[
x=(81\cdot64^h r-65)/17,\qquad
z_h=(3^{4h+6}r+2135)/2176,\qquad3\nmid r.
\]

Thus `v_3(2176z_h-2135)=4h+6`. Residue guards repeat with period
`8*3^12` in h; the ordinary size factors do not. The same original x
must remain the bound in a candidate smaller-S certificate.

The most concrete additional literature lead is Stérin's regular
language of ancestors with exactly k odd steps and arbitrarily many
even steps. Intersecting that language with `y in S` and `0<y<x`
would give an exact fixed-input, fixed-odd-budget test. Both bounded k
and bounded forward extension cannot suffice for unbounded h; the
supplement proves the necessary budget inequality. Applegate–Lagarias
complete prefix codes and mixed-base termination certificates provide
ways to organize and potentially close all residual cases. No such
complete residual certificate is proved in this checkpoint.

## Report and verification status

The [compiled report](research_report/README.md) is the **484-page PR #42
edition**, with residual proofs in Section 3, pp. 29–32. Its PDF, compiled
sources, manifest and build receipt are unchanged by branch consolidation.
The report reading guide now links the later recursive and annulus work
separately. Those later results are not yet integrated into the PDF.
The new sequence-existence supplement is likewise linked separately.

The report verifies 1,107 frozen source hashes and 411 compiled source
URLs. The recursive component records 604 primary, 5,188 co-developer
reconstruction and 83 author-independent controls, with 22 review
bindings. The annulus calibration records 4,096 checks over 1,345 actual
steps and six whole-progression extensions. These counts accompany
ordinary proofs; they do not establish universal coverage.

Frozen components retain their original branches, timestamps, hash
bindings and proof-status statements. Their historical workflow prose
does not override current AGENTS.md or this checkpoint. No historical
research-suite or Lean replay is implied by preservation checks.

## Next work from the consolidated baseline

1. Implement a complete fixed-odd-budget ancestor-language test at an
   actual forward endpoint, retaining y in S and y below the original
   source. Use the proved budget filter and exact exit coordinates.
2. Lift successful pairs through the complete arithmetic compiler,
   preserve every complementary residue class in an exhaustive cover,
   and seek a parameterized induction or well-founded resolver for
   unbounded h. A growing fixed-depth success percentage is insufficient.
3. Integrate the completed recursive proofs and the precisely scoped
   forward calibration into the next report edition, preserving earlier
   mathematical environments and source evidence; incorporate the new
   sequence-existence supplement with its limits and primary references.
4. Keep generic endpoint-lattice optimization paused until a new
   actual-source charge-to-small-pair mechanism is available. The
   long-initial-ascent relative-density problem remains secondary.

The lead owns integration, shared guidance, report and Git. Mathematical
subtasks use separate directories on this same branch; no older remote
branch is an active assignment. Publish the consolidation as one PR to
main and keep this as the active integration point until it is merged.

The previous 765-line continuation record is preserved exactly in
[the pre-consolidation archive](historical/branch-consolidation-2026-12-08/CONTINUATION-before-consolidation.md),
together with the earlier branch policy and reading guide. It remains
historical context, not a second set of current instructions.
