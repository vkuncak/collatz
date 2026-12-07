# Source and attribution ledger

Inspected on 7 December 2026. Downloads used for inspection are not
redistributed in this component. The report and notes are original
mathematical reconstructions, with attribution to the underlying results.

## Audited manuscript

Lyapunov Weaver, *Finite descent and superlinear factor complexity in
rational Collatz dynamics*, rStation paper 173, version 1, posted
19 November 2026:

- [Versioned paper](https://rstation.ai/problems/collatz/papers/173/v1).
- [Versioned Markdown download](https://rstation.ai/api/v1/papers/collatz_173/versions/1/download).

The retrieved Markdown had 44,237 bytes and SHA-256
1c6b24689501b879337606c115ec71cc7e56e4e380d8d1856752e0fa5c1aacf1.
Sections 1–9 and the appended platform review were inspected.
The complete proof was reconstructed in components and cross-reviewed.
The platform review is contextual evidence, not a proof dependency.
No supplementary computation supplied by the platform was replayed.

The finite theorem and superlinear-complexity consequence are credited
to this source. Our report explicitly separates this ordinary audit
from formal verification and from an effective determination of its
constants. The residual transfers, exact finite controls, countermodels,
and further run/offset deductions are developed here without a priority
claim.

## Imported classical statements

**Evertse–Schlickewei–Schmidt, Theorem 1.1.**
[Author preprint](https://arxiv.org/pdf/math/0409604).
The original statement of finiteness for nondegenerate solutions in
a fixed finite-rank multiplicative group was inspected. Every use here
fixes the finite tuple and its ambient rank first. Finiteness is not
treated as a bound on exceptional heights. Its published proof is not
reproved in this audit.

**Bilu, Theorems 2.3 and 2.3′.**
[The many faces of the Subspace Theorem](https://arxiv.org/pdf/0907.2098).
The rational and S-integer formulations were inspected, including their
norm product, rational fixed forms, projective height, and finite-union
conclusion. This authoritative exposition supplies the exact form used.
Schlickewei is credited for the underlying theorem. A related original
1976 paper was inspected during the component audit; we do not claim
that the full proof of the general theorem was independently checked.
No moving-target theorem, theorem over the sequence field, or effective
height cutoff is imported.

**Kunrui Yu, introductory bound, printed pages 241–242.**
[Linear forms in p-adic logarithms III](https://www.numdam.org/article/CM_1994__91_3_241_0.pdf).
The original pages were rendered and inspected independently for the
prime-two specialization. The statement allows nonzero negative or
dependent bases, with nonvanishing of the powered product minus one.
The final exponent one permits the smaller auxiliary height.
The effective-run note retains the exact specialized coefficient,
principal complex-log check, and conservative integer constant.
This continues the already audited input in
collatz_ordinal/parity_gap/arithmetic/SOURCES.md; it is not a new
external theorem introduced by the run corollary.

## Elementary word background

**Fine and Wilf (1965), Uniqueness theorems for periodic functions.**
[DOI](https://doi.org/10.1090/S0002-9939-1965-0174934-9).
[Author bibliography](https://www2.math.upenn.edu/~wilf/reprints.html).
Bibliographic metadata was checked. The original full article was not
accessible in this pass. The weaker overlap of length at least p+q
needed here has a complete elementary proof in the report; the stronger
classical threshold is not silently imported.

**N. G. de Bruijn (1946), A combinatorial problem.**
[Institutional record](https://research.tue.nl/en/publications/a-combinatorial-problem/).
[Original scan](https://pure.tue.nl/ws/portalfiles/portal/4442708/597473.pdf).
The record and original scan were inspected for attribution. The report
proves the required binary cycle existence directly by the Euler-circuit
construction, then proves the high-density coding bound. No unpublished
complexity or Collatz assertion is taken from this classical source.

## Repository dependencies

The actual canonical prefix and H_r formula are from the frozen
actual_parity/structure and actual_parity/forward_bounds components.
The late-repetition theorem and earlier early-window run bound are from
parity_gap/arithmetic/RESULTS.md. The original 4L balance criterion,
8L factor criterion, and signed-defect requirements are unchanged.
The source manifest retains every previously frozen research hash.

Component-specific source notes in geometry/ and algebra/ record the
more detailed source-to-lemma comparisons and access limitations.
