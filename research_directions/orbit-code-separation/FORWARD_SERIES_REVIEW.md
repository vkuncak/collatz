# Independent review of the forward series in two completions

Reviewed `FORWARD_TWO_COMPLETIONS.md` in full.

**Result: passed.** The direct consequence of uniform reciprocal sparsity
and the converse are correct, with the stated nonrepeating-orbit scope.

- Multiplying the actual Syracuse identities and telescoping the affine
  recurrence both give `2^S_n y_n/3^n=y0 P_n=y0+Q_n` exactly.
- Distinctness permits the global reciprocal bound and makes every finite
  orbit threshold eventually absent. Thus `P_n` has a finite positive
  limit, `Q_n` has a finite positive real limit, and the future minimum
  tends to infinity. No rate in n follows from this observation.
- Oddness gives the exact dyadic error `2^(-S_n)`. Conversely, the dyadic
  tail of any positive valuation code has exact valuation S_n, because
  its first term has that valuation and every later term has a larger one.
  Clearing the ternary denominator therefore reconstructs positive odd
  integer checkpoints and their exact actual valuations. A repeated orbit
  would make the correction product, and hence the real series, diverge.
- The first omitted real summand gives the exact lower error product
  `3^(-n-1)`. The numerator of Q_n is a ternary unit, so its reduced
  denominator is exactly `3^n`. This verifies both the rational-height
  version and the three-completion product lower bound.
- The six specified linear forms have total absolute-value product exactly
  `3^n*(alpha-Q_n)*2^(-S_n)`, hence at least 1/3. They cannot yield the
  usual small-product contradiction even under a hypothetical independent
  algebraicity theorem for alpha. Other approximants or forms are not
  excluded by this calculation.

The attribution to classical Garcia--Tal sparsity is appropriately limited
to a deduction from that input. The dyadic series itself is already part of
the report's Bernstein background. No numerical test is necessary for these
algebraic and positivity identities.
