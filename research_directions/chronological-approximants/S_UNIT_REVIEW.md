# Independent review of the shifted-state unit-equation note

Date: 2026-12-07. Reviewer: chronological-arithmetic component.

**Verdict: passed.** This is ordinary mathematical review, not formal verification or external peer review. The reviewed files are `../root/SHIFTED_STATE_S_UNITS.md` and `../root/verify_shifted_units.py`.

## Main theorem

The transformation

\[
 B=3(y+1)/2,\quad C=2^{a-1},\quad A=2^{a-1}(y'+1),
 \qquad B+C-A=1
\]

is exact. For `a>=2`, all three terms are nonzero and the three two-term subsums have the stated strict signs. Thus there is no lost degenerate family. At `a=1`, the exact degeneracy `A=B,C=1` explains why that case must be excluded.

The group used in the draft is the product `U_S x <2> x U_S`, whose rank is `2|S|+1`; it is not incorrectly treated as rank `|S|`. The ESS estimate therefore gives exactly `exp(18^9(2|S|+2))`. Its coordinate triple determines the original transition uniquely. The finite theorem counts distinct transitions and does not bound repeated visits to a cycle.

I independently opened the primary ESS author manuscript, <https://arxiv.org/pdf/math/0409604>, and checked Theorem 1.1, the definition of nondegeneracy, and the product-group rank convention on pp. 807–810.

## Consequences and quantifiers

On a nonrepeating positive orbit, there are infinitely many exits, because the valuation of `y+1` cannot support an eventual all-one tail. The exit starting values are distinct, so fixed-prime unit-equation finiteness gives only finitely many exceptions along that orbit. Thus the largest prime factor of the product of two shifted endpoints tends to infinity along exits.

The plateau translation is correct: within a valuation-one run, only powers of two and three change in `y+1`, so its cofactor prime to six is constant. Eventually no adjacent pair of plateau cofactors can both be smooth over a fixed prime set. This proves the stated lower density of one half and `max(W_j,W_{j+1})->infinity`. It does not prove `W_j->infinity` individually or a rate in the original orbit index.

The weak quantitative consequence also has the correct constants: with `d_K` non-{2,3} primes in the union for `K` distinct exits, the rank is `2d_K+5`, yielding `log K <= 18^9(2d_K+6)`.

Neither real convergence nor algebraicity of the real limit is used in this unit-equation theorem. The preceding approximation calculation explains why these shifted states are relevant, but it is not an assumption needed for the finite transition bound.

## Published wave-minimum comparison

I directly inspected the publisher's PDF at the URL in the root note, including its prime-set definition (p. 3), Theorem 1.2 (p. 4), and Conjecture 3.2 (p. 8). The prime set does include both `mu+1` and the first later value `T(mu)`. Thus the displayed two-variable reduction `3(mu+1)/2 - T(mu)=1` is valid. Its two terms are units over the proposed fixed set, and distinct wave minima give distinct solutions. No upper bound for wave height is required.

The conclusion is confined to the assertion called Conjecture 3.2 in that paper. It does not settle its density conjecture or Collatz. The note's attribution and explicit lack of a priority claim are appropriate.

## Finite checker and scope

The finite checker faithfully verifies the mapping, inverse mapping, all nonempty subsums, degeneration at `a=1`, and the plateau and shifted-numerator identities. Its finite ranges and its exclusion of any computational verification of the deep theorem are explicit. The independent periodic-center checker in this directory additionally verifies the reduced denominator and full local product formulas on finite actual orbit prefixes.

No mathematical correction is required for the reviewed root note. A separate extension to fixed positive rational centers `c>1` is proved in Section 7 of `ARITHMETIC_APPROXIMATION_EXTENSIONS.md`; its unit-equation proof excludes smooth adjacent shifted states at every step, because the all-one degeneracy is specific to `c=1`.
