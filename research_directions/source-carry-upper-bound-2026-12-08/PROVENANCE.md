# Provenance of the carry upper-bound round

Date: 8 December 2026. Parent main:
`d0f5c28f4d1c4d38492347faa4603fc5eb983255`, after merged PR #31.
Branch: `research/source-carry-upper-bound-2026-12-08`.

The current user request is **“Work on an upper bound.”** In the active
checkpoint the specific sufficient target is
`e_(q+1)-e_(p+1)<=m/60`. Earlier session authorization covers continued
research, report integration, repository cleanup, and opening a PR.
It does not authorize merging the new PR.

Before editing, the current tree and instructions were read, main was
fetched, and PR #31 was checked through GitHub: it had been merged with
merge commit `d0f5c28f4d1c4d38492347faa4603fc5eb983255`. This observation
does not attribute the human or client behind that merge. The present
round created its own branch from that merged parent.

Three continuing assistant research tasks worked in parallel: actual
source dynamics, exact source precision and stopped carry, and cofactor
arithmetic. The lead derived the cut transport, full-endpoint upper
estimate, and comparison with the necessary loss bound. Ownership of
new files was separated. Older research components and receipts were
not edited.

The preceding report established the exact carry recurrence and a
growing shallow-free initial window. This round derives the stronger
exponentially small **total** carry bound on that window, a cumulative
budget optimum and actual stopping theorem, an exact residue decoder,
and an adjacent-cofactor conditional upper certificate. The source
window and unit-equation inputs are inherited, attributed results.
Opening their primary bibliographic sources again is not a new proof
audit or an independent proof of their quantitative specializations.

The lead reopened the primary Beukers--Schlickewei author manuscript
and checked the statement of Theorem 1.1, including the rank convention
and `2^(8R+8)` bound. The new pair-group reduction adds two ranks and
counts `K^2` ordered coset pairs. Yu's primary paper was also reopened;
the numerical moving-time inequality is imported from the frozen
repository specialization, with its existing scope.

No earlier chat-only unproved announcement is used as a premise. The
new claims have complete ordinary proofs in this component. Progress
messages described intermediate deductions; their status here is
determined by those proofs and the recorded internal reviews, not by
the wording of a chat update.

The uniform target through the exposed cut remains unproved. In
particular, no proposed cofactor coverage hypothesis, high-bit
statistical heuristic, or generic actual control is silently promoted
to a property of the prescribed source. Written proofs, finite controls,
inherited external inputs, and internal assistant reviews have separate
roles. No external peer review or new Lean proof is claimed.
