# Root proof and integration review

Status: PASS. Ordinary mathematical review, 7 December 2026.

The three-term integer equation, its positive nonzero right-hand side,
and every proper subsum were independently derived. The only vanishing
pair is precisely `2^a c'=3c-1`. For a fixed ordered center pair the
variable triple recovers the actual transition, so the ESS bound on
distinct triples transfers to distinct labeled transitions. Denominator
primes remain in fixed coefficients, and the rank is 2|S|+1.

Odd numerator and denominator are needed for the deterministic anchor
edge and for the strictly positive integer dyadic budget. The denominator
change does not alter valuation: `v2(dy+u)=v2(y+c)`. Actualness and positivity
are retained at each transition. The proof of simultaneous escape needs
nonrepetition to pass from finitely many distinct exceptions to finitely
many exceptional times; the repeated y=1 control correctly blocks the
unqualified extension to cycles.

The source-height argument is independent of the unit theorem. It works
for every actual labeled finite path, including paths with repetitions.
The real budget uses `H=log2(U(y0+1))`, never floor(H). The integer budget
uses the coarser growth estimate and its own exact floor. Partitioning at
q nonzero phase defects gives the correct q+1 zero runs, including empty
runs at endpoints. The uncovered-state estimate counts at most two
incident edges per uncovered state and retains distinct starting states
for ESS counting.

For the residual corollary, the finite exceptional set has some maximum
starting state M, but its count does not bound M. For all sufficiently
large r, survival puts the entire path above M. The simpler estimate
`z+1 <= (3^(L+2)+93)/64 < 3^L` is valid for L>=1, since 93<55·3^L.
The objective slope 17/8 exceeds log2(3). This proves necessary escape
from fixed C,S for large residual survivors, not their nonexistence.

The explicit reset family has integer positive odd sources, binary
pattern `((10)^(3k)0111)_2`, initial precision 3, and exactly one initial
valuation1 before the prior shadow family. Its unbounded center reset
uses increasing source height. The finite controls and written proof
retain the original target; exit from the shadow is not claimed to imply
descent or termination of the entire family.

Both production drivers were replayed after copying into the continuation
worktree. The final manuscript adopts the independent review's wording
corrections: finite controls directly test the integer height budget and
the exact identities underlying the proved real bound; the initial
state is equal to, rather than strictly above, its original source.

All older frozen research sources remain unchanged. The new report
theorems have written proofs, and their finite tests have explicit scope.
No proof-assistant certification, universal residual descent, Collatz
proof, or external peer review is claimed.
