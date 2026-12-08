# Internal mathematical and integration review

Date: 8 December 2026. Parent: `913aeaf033f797d4ae8affca5af1586c51fec18e`.

## Review method

Three parallel agents investigated source time, cap geometry, and occupation;
the root agent investigated multiplicative rank/cosets and reconciled the
results. Each main contribution was read by an agent other than its author.
The root also independently read all four complete notes and the two recovered
precision/cylinder proofs. Targeted exact suites check identities and boundary
constants separately from those ordinary mathematical reviews.

This is internal assistant review. It is not external peer review, Lean
verification, or independent rediscovery of the inherited deep inputs. The
prior chat-only items were first preserved in [PROVENANCE.md](PROVENANCE.md)
and the local provenance notes. Proposed source bounds were not promoted to
theorems because they had appeared in a progress message.

## Mathematical findings

| Contribution | Independent review | Main checks |
|---|---|---|
| Source time and shallow entry | Cover agent and root | Shortcut clock starts at `H_r`; `t_i=1+S_i`; a next valuation at least two gives the even run at `S_i+2`, while valuation one is handled separately. The first-entry induction assumes no future guards, and the integer window follows from exact powers. |
| Delayed bounded ramp | Occupation agent and root | Arbitrary protected prefix, zero-slack join, hitting bound, all retained feasibility conditions, both real band edges, blocks crossing into the tail, score change including a possible extra gap, and full formal/actual distinction. |
| Exact carry and potential obstruction | Root | Cofactor recurrence, terminal-odd backward implication, the one-index shift in telescoping, strict loss margin, compact entry interval, linear tail length, and local boundedness/oscillation assumptions for the potential theorem. |
| Source precision and long windows | Source agent and root | Two lifting calculations, the extra terminal-odd bit, inverse modulus `2^(S-51)`, ordinary parameter below that modulus at shallow precision, both divisibility directions, future-window fit, and no future-guard assumption. |
| Intrinsic rank and coset escape | Source agent | Product rank, one coefficient-pair generator per fixed label pair, `K^2` cost, distinct solution starts, zero chains, fixed-`D` order of limits, effective threshold strictness, and rational-power-closure requirement. |

The root read the occupation verifier's modular nested-source evaluation,
inverse lifting, terminal-odd cylinders, independent ordered-cofactor sums,
direct real affine replay, compact-entry controls, and finite window checks.
The source reviewer separately checked its source precision routines. The
cover reviewer read the source verifier's exact logarithmic enclosures and
strict integer rounding. The occupation reviewer read the cover verifier's
independent schedule enumeration and negative cost control. The source
reviewer read the rank verifier's exponent-vector elimination and scaling.

## Corrections and clarifications made before freezing

1. The loss test is defined for the retained critical-total endpoint class;
   failure of an exposed actual prefix does not assert its actual future
   critical total or band endpoint.
2. The carry target `e_(q+1)-e_(p+1)<=m/60` is explicitly unproved. Its
   effective conditional cutoff is 2593, with exact numerator margin 176.
3. The potential obstruction uses a fixed locally bounded function `phi`
   with `phi(x)=o(x)`, and phase oscillation `o(L)` on slack one. It does not
   rule out potentials that use full source reachability or growing congruence.
4. The delayed-tail deletion proof includes blocks starting before the tail.
   Such a block is still at most ten positions long, so no uncharged boundary
   block is hidden in the score equality.
5. The bounded ramp also satisfies the full inherited pointwise parity-run
   inequalities in its direct-after-`P` version; the run statement is not
   silently extended to an arbitrary protected-prefix junction.
6. The arithmetic obligation is a source **coverage lower bound**, or escape
   upper bound, within the rank/coset budget. The finite necessary inequality
   and size budget alone are not a contradictory source estimate.
7. Long future words require actual continuation and terminal oddness, but
   no target guards after the selected cut. The two dictionaries remain tagged.

## Exact boundary checks and scope

The integer early certificate at the first nonbase parameter is
243437817695702 additional odd steps. The immediate-profile comparison starts
at `r=42`; the sole base parameter is checked separately. The delayed formal
construction uses `L>=3500`, preserves any feasible prefix of at most
`floor(L/6)` positions, and has explicit real endpoint and score proofs.
These are different assertions with different hypotheses.

The carry recurrence gives a necessary growth lower bound; positivity and
the initial cofactor 13 do not give its opposite. The rank lower bound has
only logarithmic size relative to `L`. Neither fact supplies a contradiction
for the full prescribed-source class. The next useful result must prove
an explicit source upper or lower estimate with the stated transfer.

The four new finite suites and all available hash bindings are combined in
[validation.json](validation.json). The aggregate preserves all 767 parent
source hashes and 188 historical formal-artifact hashes. Repeated runs are not
counted as new evidence. Historical research suites and Lean are not replayed;
the base actual trajectory is a separately identified finite control, and no
nonbase full trajectory is constructed.

The report integration has separate transcription, build, source-link,
preservation, and visual checks. It must not claim those checks were part of
the mathematical suite or that a compiled PDF formally verifies a theorem.
