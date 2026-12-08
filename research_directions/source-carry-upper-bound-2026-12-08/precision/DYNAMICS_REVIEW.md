# Independent internal review of the actual early-carry upper bound

Date: 8 December 2026. Reviewer: the source-precision subagent, separate
from the dynamics author. This is an internal assistant review, not
external peer review, formal verification, or a fresh audit of Yu's theorem.

## Reviewed snapshot

The complete proof note, verifier, and report fragment under `../dynamics/`
were read. Their final hashes are:

| File | SHA-256 |
| --- | --- |
| `ACTUAL_EARLY_CARRY_UPPER_BOUND.md` | `b74de0d48d81a1376e94b5d47e7be234a756ee4ab40a6b9fd17c7e96bb9ea4fc` |
| `verify_early_carry.py` | `a8ca33c5e719e622c7d4ae856c34888f1b81316b72953a1756eda5b81b651d0f` |
| `report_fragment.tex` | `be8c58b0f0fadbb197bed215ede1687257324701bdc9ab7d9e205cbecd6ac106` |
| `validation.json` | `54f5e8c0bd6828dbe50fa2fc7c30d0cface22f938be19299fb665a328a3fdc41` |

The receipt records **83,780 passing exact assertions** and seven dependency
bindings. I independently recomputed all seven hashes and found them current.
I did not rerun the suite or add its assertions a second time.

## Proof and transcription review

No mathematical correction was needed. In particular:

- The actual induction uses the inherited source-sensitive scalar bound
  without assuming future guards. Strict integer rounding correctly gives
  `S_(p+J)<=A-8`, and positivity gives the stronger earlier totals
  `S_(p+k)<=A-8-J+k`.
- The carry sum, `Q_J`, and `epsilon(L,J)` have the correct factors of
  three and powers of two. Both strict dyadic exponent bounds follow from
  `3^12>2^19`; the empty window is treated separately. No missing factor
  of the window length appears in the geometric sum.
- The positive real reciprocal-moment formula and the floor-valued slack
  margin have the stated constants. Their actual-state and shortcut-guard
  interpretations preserve the original target and coefficient normalization.
- The stronger integer window uses the correct bit length of
  `6*10^16(r+1)`, the exact comparison `3^53>2^84`, and the nonnegative
  numerator at every `r>=4`. The first-nonbase certificate is consistent
  with the earlier, weaker integer window.
- The reciprocal-state and nonlinear logarithmic-correction formulas
  have the correct endpoint shift: the last certified state determines
  the next carry increment, without asserting a new final-state guard.
- The substitute-source control explicitly changes both source and
  normalization. Its source cylinder retains terminal oddness. The
  coefficient gap, state-height bounds, elementary distinctness proof,
  and `h/6>m/60` comparison are valid. It is not presented as a prescribed
  source counterexample or as a full guarded continuation to the cut.

The report fragment faithfully transcribes these proofs and their scope,
including the inherited source clock, the exact generic-cylinder residue,
the empty base window, and the distinction between an initial certificate
and any assertion that shallow entry subsequently occurs.

## Verifier and evidence review

The driver checks the positive-composition maximum against independent
enumeration, exact integer exponent certificates, symbolic and exact
slack bounds, and reciprocal moments. Its auxiliary odd `L` profiles are
explicitly algebraic controls, not actual nonbase prescribed sources.
Its actual generic examples have exact valuations and the altered
normalization asserted in the proof. Only the accessible base source is
materialized. Neither the inherited Yu theorem nor a nonbase full source
trajectory is represented as numerically verified.

**Verdict:** proof, report transcription, code, and bound receipt pass
this independent internal review.
