# Round 3: ternary centers, variable runs, and forward thresholds

The remaining two-phase equation now has a fixed 3-adic center for each
deficit K. Its permitted even exponent is the r-digit truncation of that
center, followed by a prescribed signed tail. The sole rational center
occurs at K=2, where the required tail is impossible. Thus the entire
K=2 branch is uniformly excluded. An independent elementary valuation
proof reaches the same conclusion. See `three_adic/NOTE.md`.

The repeated-block obstruction also extends to genuinely variable even
runs. Every fixed finite-phase word whose odd and even run lengths are
fixed integer polynomials in 3^r has only finitely many smaller-source
hits at any fixed anchor. The proof uses the finite order of a nonzero
restricted 3-adic analytic numerator. It does not claim a numerical
cutoff for every polynomial parameterization. Explicit one-phase cutoffs
and a two-phase cancellation example are supplied separately. A verified
Yu bound further excludes polynomially bounded even lengths in r for
the one-phase anchor case. See `bounded_runs/BOUNDED_RUNS.md`.

For a first forward coefficient crossing with s odd steps, the ordered
offset is at most s*3^(s-1), so the exceptional source threshold is
tau(s)=s*3^(s-1)/(2^ceil(s log_2 3)-3^s). Rhin makes this polynomial
in s. The exact maximum over an odd-count budget occurs at its last
upper Stern–Brocot record. This gives certified crossing budgets for the
first four residual inputs, including 397,573,378 odd steps for r=3
and 8,698,648,824,056,032,456,078,192 for r=4. Crossing within the
budget forces actual descent; occurrence of a crossing is not proved.
The sharp formal offset bound and eight actual crossing controls are
also recorded. See `polynomial_thresholds/RESULTS.md`.

The forward threshold and record interpretation are credited to the
related 2026 van Tol draft as well as independently derived and checked
here. Its claimed formal validations and large empirical trajectory
checks are not adopted as evidence in this repository.

## Review and correction

The root reviewed the three mathematical components. A second reviewer
checked the variable-polynomial proof and the original rendered Yu
statement. That source check caught a mismatched preliminary constant
formula before integration. The final notes use the actual introductory
bound, its principal-complex-logarithm normalization, and the exact
majorant 418755617984000 < 10^15. The corrected receipt was regenerated.
No version with the mismatched formula was committed.

Exact controls include 300 center/tail cases, 9,830 K=2 exponent checks,
1,746 polynomial residue cases, 4,404 first-crossing words, and all
20,000 initial tau values. The finite checks corroborate their stated
algebraic components; they are not proofs of universal coverage.

## Decision for Round 4

Use the fixed-center equation to couple distinct deficits and determine
the required higher precision. Transfer Yu's estimate uniformly over
the varying deficit K, retaining the dependence on the algebraic
height. This should test whether all polynomial even-run budgets in r
can be ruled out, rather than only a single fixed deficit.
