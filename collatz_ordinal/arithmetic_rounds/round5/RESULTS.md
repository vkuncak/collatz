# Round 5: algebraic targets close the outermost branch

The decisive result is a genuine transfer of Yu's theorem to an
algebraic target of the exact inverse equation:

**No smaller two-complete-phase source at W_r has K=r, for any r.**

At that boundary, the phase classification forces b=2*3^(r-1).
The inverse numerator is the value of a quartic at 4^(3^(r-1)).
Its Hensel root has degree at most four and logarithmic height O(r).
Yu bounds the inverse valuation by a quadratic in r, whereas the
full source inequality requires it to exceed 2*3^(r-1). The inequality
is contradictory for r>=64. Fresh exact modular certificates exclude
the remaining 63 cases. See
[the complete proof](algebraic_boundary/RESULTS.md).

The construction extends to all deficits while retaining the growing
algebraic degree. Every possible two-phase source satisfies

    3^(7K-6r) < 10^21 (r+1)^3.

Thus K<=6r/7+O(log r). For each fixed boundary band K=r-j,
an explicit conservative exclusion begins at r>=max(14j,128).
The degree grows as at most 5*3^j and its sixth-power contribution
is present in the proof. See
[the uniform degree calculation](algebraic_bands/RESULTS.md).

## Arithmetic preparation and the literature lesson

Each fixed band has a finite list of even-length cofactors. Exact
ternary congruences give uniform residue sieves and exponential spacing
between hypothetical successes for each fixed cofactor. A precision-64
certificate for the maximal deficit independently excludes a very large
finite interval. These remain useful exact identities, although the
quartic proof now excludes the whole maximal-deficit branch. See
[the boundary congruences](boundary_deficits/NOTE.md).

The [approximation audit](padic_approximation_audit/RESULTS.md)
derives the exact quartic root and its rational logarithmic truncations.
Those truncations lose the precision needed for a contradiction, and
the directly inspected additive Padé theorem fails its hypotheses at
the proposed encodings. The successful transfer retains the algebraic
root and the exponential inverse-depth requirement. This resolves the
particular branch without making an unsupported general claim about
irrationality measures or logarithms of logarithms.

## Independent review and exact controls

Root and two researchers independently derived and checked the
quartic transfer, including the local completion Q_3, global degree,
logarithmic height, principal complex logarithm normalization,
nonvanishing, and Yu's exponent-one refinement. The degree-dependent
extension received the same source-to-proof review. All constants
are bounded by stored exact integer inequalities.

Controls include 1,030 direct boundary numerator comparisons, 384
discrete logarithms compared with complete small power tables, 64
independent logarithm/power-limit comparisons, 200 quartic/logarithm
controls, 599 exact truncation tails, all 63 finite cases completing
the maximal-deficit theorem, and 576 phase/polynomial/Hensel cases
for the general degree bound. No numerical 3-adic logarithm or
unverified floating-point constant is used.

The proof-review record and receipts distinguish these controls from
the uniform theorems and from the published external input. No new
Lean proof or universal residual coverage is claimed.

## What follows from the five rounds

The two-phase construction is substantially constrained, but the
remaining deficits and longer inverse words remain open. The forward
polynomial threshold is now a completed conditional argument, with
an actual coefficient-crossing event still to prove. The next work
should retain controlled algebraic degree and height in inverse
arguments, and seek the actual forward crossing within the proved
budget. No infinite positive residual subfamily was constructed in
these five rounds, and Collatz convergence is not proved.
