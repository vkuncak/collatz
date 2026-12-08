# Independent review of the full-cut transfer and endpoint upper bounds

Date: 8 December 2026. Reviewer: dynamics agent, distinct from the root
author. Baseline: `d0f5c28f4d1c4d38492347faa4603fc5eb983255`.

Reviewed proof:
`research_directions/source-carry-upper-bound-2026-12-08/TRANSFER_AND_GAP.md`.
SHA-256: `238534a3eaf410c5284ef45045ff339721cd539d88f826a385a14bab1a740bda`.

Also read in full:

- `verify_transfer.py`, SHA-256
  `dc44ae3ff48e35a5afda54483ae92bfe0c843a953c9a13496ef95b3024c04995`;
- `transfer_report_fragment.tex`, SHA-256
  `e10fd7f8b6d9b66abb8afdf1b52fa6a4f5bb3a2b4c0127eb43b65ca034bb65b4`.

These two paths are relative to the same component directory.

**Result: pass, with no mathematical correction requested.** This is
internal assistant mathematical review, not external peer review or a
formal verification replay. The proof was read without editing its
owner's files. The scope is the two propositions, the source-window
substitution, the displayed contradiction constants, the exact control
driver, and their TeX transcription. No rendered-page inspection is
claimed in this record. The final proof change after the initial review
corrected two sibling link filenames; the mathematics is unchanged.

## Proposition 1: guarded prefix plus tail

The visit-to-carry shift is correct: visits `p+1,...,p+h` contribute to
`e_(p+h+1)-e_(p+1)`. The remaining interval contains exactly `d-h`
terms, and the guards give `Gamma_i^(-1)<=f_i`. Its rotation error
`3/5`, divided by three, is `1/5`. The case `h=d` correctly omits the
entire tail and its error. Only guards through the cut are needed.

The substitution of the source-window theorem preserves its empty base
case `epsilon(L,0)=0` and its endpoint indexing. `H<r<d` holds in the
declared source progression. The asymptotic coefficient `beta/4` is
that of the upper majorant, not asserted orbit behavior.

## Proposition 2: upper edge of the full central band

The exact identity `Y-Lambda*x=Gamma*(e_n-e_p)` is valid with the same
original normalization. Expanding the upper band edge gives

    B_plus/Gamma = 2F/9 - 124/9 + 1/(3Gamma) + 5/(9Gamma_p).

The separate starting increment is `1/(3Gamma_p)`. Subtracting it and
the strictly positive unexposed contribution `R_rem/3` yields exactly
the stated `2/(9Gamma_p)` term. No source or target is reset.

The constants were recomputed independently:

    -124/9 + 1/3 + 1/108 = -1451/108,
    2/15 - 1451/108 = -7183/540,
    2 beta/9 = 36341/225000.

The strict inequality is justified by the retained coefficient bounds
and the nonempty unexposed interval. The note correctly requires the
actual full critical total and central endpoint for this proposition;
it does not apply that conclusion to a prefix that only fails the loss
test. Its stated formal-real version is also valid, since the proof is
an affine endpoint comparison, not a new congruence argument.

## Remaining gap

The necessary lower bound and the proposed `m/60` target are not confused
with the proved upper estimates. The threshold computation
`4703*2593-12194703=176>0` is correct. The numerical slopes match their
exact rational values, and the note clearly says that neither full-cut
majorant currently gives the desired contradiction.

## Exact controls and report transcription

The driver separately exercises the rational band-edge expansion and
the exposed-sum indexing. Its four formal profiles retain the specified
prefix, positive valuations, barriers, terminal total, and real central
endpoint; they are explicitly not certified as actual source trajectories.
The independent real affine update matches the carry-based endpoint.
The finite parameter and rational-constant checks have the stated scope.

The report fragment preserves the hypothesis difference between guarded
prefix transport and the full endpoint estimate. Every coefficient,
strict sign, endpoint index, and displayed leading constant agrees with
the proof. The source-window comparison is correctly described as the
coefficient of a majorant, with the full-cut gap still open.
