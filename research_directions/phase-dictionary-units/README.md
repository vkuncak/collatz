# Finite phase dictionaries and source height

This component extends the fixed-center prime restriction to a fixed finite
dictionary of rational phase centers. It starts from PR #17, report commit
`26c321103b81bb3ec3edb2148248a322162c15f3`, on branch
`research/finite-phase-units`. Merge PR #17 first if it is still pending.
The separate residual block-arithmetic continuation will follow this branch.

## Established statements

Fix a finite nonempty dictionary C of reduced rationals u/d>=1 with u,d
positive odd integers, and a finite prime set S containing 2. A state y is
covered if some integer shifted numerator d y+u is S-smooth.

- For a fixed ordered center pair, the actual transition equation is a
  three-variable unit equation of rank 2|S|+1. Its only degeneracy is
  `2^a c'=3c-1`, exactly the zero phase defect. ESS therefore bounds the
  number of distinct nonzero smooth labeled transitions by
  `|C|^2 exp(18^9(2|S|+2))`. Coefficient primes are not added to S.
- Zero-defect edges form a finite graph with at most one successor per
  center. Along them the completed rational approximant stays constant,
  while `v2(d y+u)` decreases by exactly the actual valuation a.
- Every nonrepeating positive odd orbit has infinitely many states where
  **all** dictionary shifts contain a prime outside S. Late long covered
  intervals must follow a periodic anchor after a bounded transient.
- For any actual labeled finite path with q nonzero defects, set
  `U=max u`, `H=log2(U(y0+1))`, and `kappa=log2(3)`. Then
  `n+1 <= H (kappa^(q+1)-1)/(kappa-1)`.
  The weaker integer bound is `n+1 <= floor(H)(2^(q+1)-1)`.
  This budget needs neither smoothness nor nonrepetition.
- On a distinct-state covered prefix the unit-equation count bounds q,
  giving an explicit, extremely large `O_C,S(log(y0+1))` length bound.
  A related count gives a logarithmic lower bound for states escaping
  all centers. It gives no positive-density or useful prime-size rate.
- For every fixed C,S, sufficiently large residual survivors through the
  stated objective must contain an uncovered state. The threshold here
  depends on the unknown largest exceptional transition state; a bound
  for their number is not a bound for that largest state.

## Controls and limitations

The actual family `2^(3k+1)-5` follows the phase cycle `5 ->7 ->5` for k
circuits, with all phase shifts supported on 2,3. Its source precision pays
for exactly the finite repeated word. This remains possible under the theorem.

The explicit reset family

    z_k=(2^(6k+5)-11)/3 = ((10)^(3k)0111)_2,  k>=0,

has initial center1 precision 3. One actual valuation1 step reaches
`2^(6k+4)-5`; switching from center1 to center5 raises precision from 2
to 6k+4, then permits `(1,2)^(2k+1)`. Its height grows with k. This
illustrates the previously established resonant-reset obstruction and
rules out a budget using only incoming precision or center separation.

J71 fails actual odd-integer admissibility at its seventeenth claimed
odd endpoint. It is not an input to the unit theorem. Its frozen 52-bit
source precision remains the relevant diagnostic.

No theorem here forces a bad actual word to use a fixed dictionary or
fixed prime set. The unrestricted cofactor, real approximation error,
uniform residual descent, and Collatz questions remain open. No new Lean
declaration, historical Lean replay, or literature-priority claim is made.

## Files and verification

| File | Role |
|---|---|
| [FINITE_CENTER_ESCAPE.md](FINITE_CENTER_ESCAPE.md) | Unit equation, degeneracies, graph, source-height budgets, escape counts, residual implication |
| [RESET_BUDGET_AND_SOURCE_HEIGHT.md](RESET_BUDGET_AND_SOURCE_HEIGHT.md) | Independent budget proof and exact patterned reset controls |
| [SOURCES.md](SOURCES.md) | Published input and precise role |
| [ROOT_REVIEW.md](ROOT_REVIEW.md) | Hypotheses, preserved boundaries, and final integration review |
| [FINITE_CENTER_INDEPENDENT_REVIEW.md](FINITE_CENTER_INDEPENDENT_REVIEW.md) | Independent mathematical review |
| [PHASE_MANUSCRIPT_REVIEW.md](PHASE_MANUSCRIPT_REVIEW.md) | Manuscript review and adopted wording corrections |

From the repository root:

    python research_directions/phase-dictionary-units/verify_finite_centers.py --repo .
    python research_directions/phase-dictionary-units/verify_reset_budget.py --repo .

The controls use exact integers and rational numbers. They check the unit
equation reduction and its nondegeneracy cases, phase transport, the integer
height budget and identities underlying the real bound, explicit families,
and actualness/repetition boundary examples. Finite controls do not verify
the deep published unit theorem. Counts overlap and are not a count of
distinct independent inputs.
