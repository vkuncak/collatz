# Independent review of effective simultaneous prime escape

Date: 8 December 2026. Reviewer: source-arithmetic subagent, separate from
the author of the general escape note and its verifier.

## Verdict and scope

The general theorem is mathematically consistent with the complete
retained actual-loss-failure contract. No correction is requested for
the bound, its proof, or the stated asymptotic consequence. In particular,
the conclusion supplies a necessary arithmetic complexity condition for
an actual survivor; it supplies no contrary coverage bound and does not
exclude the prescribed source.

The review covered the entire current proof, source audit, verifier, and
receipt. It is an independent mathematical/code review, not external
peer review, a new formal proof, or a second execution of the verifier.

## Mathematical checks

1. **The hypotheses retain actualness and the original contract.** The
   selected states belong to the actual feasible guarded prefix through
   the original cut. The imported occupation inequality and the proved
   order theorem supply respectively the number and pairwise distinctness
   of these states. A formal coefficient word alone does not supply either
   an actual endpoint pair or the complete source congruence.

2. **The rational-center shifted equation has the correct factors.** For
   `c=u/v`, `c'=u'/v'`, and `2^w y'=3^ell y+B`, direct substitution gives
   `2^w v (v'y'+u') - 3^ell v' (vy+u) = vv'[B+2^w c'-3^ell c]`.
   The defect may have either sign. The unit-equation application only
   requires it to be nonzero, and then both fixed coefficients are
   nonzero rationals.

3. **The coefficient pair costs one additional rank.** The product of two
   positive rational `S`-unit groups has rank `2 sigma`. Adjoining the
   single element `(a,b)` yields rank at most `2 sigma+1`, independently
   of the number of coefficient primes outside `S`. Negative coordinates
   are allowed and their signs contribute only torsion. The cited
   Beukers--Schlickewei theorem therefore yields the safe bound
   `2^(8(2 sigma+1)+8)=2^(16 sigma+16)`. Scaling the coordinates and then
   applying the affine center map are injective. Distinct actual starting
   states make repeated occurrences distinct endpoint pairs for a fixed
   word and center pair. Without this distinctness, a repeated cycle would
   invalidate an occurrence count.

4. **The published input is separately attributed.** The first-page
   Theorem 1.1 in the linked author manuscript was independently inspected
   during this research round. Its `2^(8R+8)` bound and rational-closure
   hypothesis match the application. The publisher metadata gives the
   1996 publication; the accessible manuscript's 2007 date is not presented
   as the publication year. This review does not claim a new proof of that
   deep input or a fresh primary-source verification of the inherited Rhin
   estimate.

5. **Zero-defect growth uses a center-normalized quantity.** Its exact
   ratio is `1/[1-B/(3^ell c)]`; positivity of `2^w c'` ensures the
   denominator is positive. The first term of the ordered numerator gives
   `B>=3^(ell-1)`, whence the ratio is at least
   `eta_C=3c_+/(3c_+-1)`. The available potential range has ratio strictly
   smaller than `17c_+/c_-`. Thus `R_C` edges are impossible, and the
   asserted bound is `R_C` vertices, with no off-by-one loss. The case
   `C={1}` correctly gives `R_C=7`.

6. **The finite return dictionary is uniform.** The selected coefficient
   range gives total valuation at most `floor(D kappa)+4` for every word
   of length at most `D`. The number of positive compositions of totals
   one through `W_D` is `2^W_D-1`. Counting all of them overcounts the
   realizable returns safely. When `E>=2`, the selected gaps have total
   length at most `d-1`, so at most `B_D` gaps are long. The current note
   also handles `E<=1` explicitly without inventing a gap.

7. **Vertex deletion is valid for arbitrary coverage patterns.** Choosing
   one smooth center at each covered vertex is sufficient. Removing `U`
   uncovered vertices creates at most `U+1` covered path components;
   deleting long and short nonzero-defect edges creates at most a further
   `B_D+F_D` components. Every surviving component is an existing
   zero-defect path and contains at most `R_C` vertices. No return between
   formerly nonadjacent covered vertices is added. Rearrangement gives
   exactly the displayed lower bound for `U`.

8. **Constants and limiting order are correct.** With `D+1=64R_C`, the
   long-edge charge is at most `3m/256`, and
   `233093/9000000-3/256=510497/36000000>0`. For each fixed `D`, the
   condition `2^(16|S_m|)=o(m)` makes its nonzero-edge bound negligible.
   Taking the lower limit first and then the supremum of the resulting
   bounds over fixed `D` gives `mathsf a/(R_C+1)`. This does not use a
   moving word dictionary. The count is uniform in the identities of the
   primes, so pools chosen after seeing each trajectory are permitted.

9. **The simultaneous quantifier and large-prime example are sound.** An
   uncovered vertex has a prime outside the pool in every center shift;
   different centers need not share that prime. All primes at most
   `floor(log_2(m)/32)` form a pool of at most that size, giving the stated
   elementary square-root estimate without a prime-counting theorem.
   The positive-proportion statement is measured relative to `m` and is
   conditional on the selected actual loss-failure sequence.

## Verifier and receipt review

The verifier uses exact integers and `fractions.Fraction`. Its controls
cover 1,023 positive valuation words, each instantiated on two complete
odd cylinders; all ordered pairs from six rational centers; minimal
zero-chain constants for five dictionaries; all 17,711 coverage and edge
deletion patterns on paths of up to ten vertices; rational prime-exponent
matrix ranks; exact density simplifications; and growing-pool rounding.
It also includes a repeated fixed-point countercontrol to show why
distinct endpoint pairs are necessary.

The implementation was read in full. The source residue is modulo
`2^(w+1)` and checks terminal oddness by replaying every valuation. The
group-rank examples compute rational matrix rank from both coordinates'
prime-exponent vectors; the sign is correctly omitted as torsion. The
word-total logarithm is evaluated by the exact bit length of `3^D`.
The graph enumeration deletes only existing edges whose endpoints are
covered and directly verifies both the component count and the
rearranged escape inequality.

The recorded category counts sum to **388,369**, exactly the receipt's
assertion total. All five receipt source bindings were independently
rehashed and matched. No duplicate suite execution is claimed by this
review. These controls test identities, constants, and finite instances;
they do not establish the imported deep theorems or replay a nonbase
residual trajectory.

## Reviewed file bindings

SHA-256 values at completion of this review:

| File | SHA-256 |
|---|---|
| `NEAR_TARGET_PRIME_ESCAPE.md` | `534719a897dae802f3926f12c4d824f2dba123b74c475e13134cab87f419f3d1` |
| `SOURCES.md` | `4b3705208c5afccfcd5d005975dbac05e508b13ce126b8a8eab4b0a3067714a1` |
| `verify_prime_escape.py` | `1c85be8ca24a5b37299389019a1afd9c99f5113d8d34e494e09307e18706ea4f` |
| `prime_escape_receipt.json` | `5432b9cea86c8ad7209be0c633808692bd666842eaf192abba76e1cc0b48a931` |

All paths in the table are relative to this component's root. The
receipt additionally binds the order theorem and the frozen occupation
theorem; those hashes also matched during the review.
