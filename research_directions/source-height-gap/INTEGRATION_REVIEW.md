# Root mathematical and scope review

Reviewed on 7 December 2026 against merged main after PR #11.

The root read the complete height/debt, exact-mean, lower-tail/support/carry,
no-Haar, and deep-conductor derivations. The result is a pass at the level of
ordinary mathematical proof, with the following boundaries retained.

- The ordinary-height event selects the actual source only when its binary
  length is retained and `h<=s`. Its mass is zero or one word divided by the
  exact remaining composition count. The discrepancy restriction is about
  general source distributions, not an impossibility theorem for excluding
  a particular bad path.
- The actual source is unrestricted Syracuse iteration. In the growing
  mean-two family, `k=2` starts at one: every first step reaches one, and
  strict source descent is asserted only for `k>=4`.
- The no-descent product has one artificial rational input. Its first
  factor is bounded using `3*zeta+1>=2N`; the later actual inputs are at
  least `N`. The logarithmic debt inequality is necessary, not equivalent
  to the full path restrictions. A denominator-three restart cannot be
  used in ordinary integer induction.
- The residual cutoff calculation includes survival at the cutoff
  endpoint. Its gain is the old balance margin, and it does not prove a
  new descent interval. The explicit `r=2` example compares with the
  original `N`, as required.
- The first-moment formula, critical square-root growth, two off-critical
  regimes, and Gaussian window have separate proofs. No passage of first
  moments through weak convergence is assumed. The polynomial generating
  functions are ensemble moments, not a polynomial ranking certificate.
- The finite lower-tail identity excludes the one-letter equality edge.
  Its exact exponent and polynomial-scale estimates use a finite
  binomial ratio. The positive-kernel proof does not substitute limiting
  weak convergence at a shrinking scale.
- Full support uses the attributed fair greedy construction, with its
  one-count proof, and tracks general probabilities. The finite prefix
  falling-factorial law preserves the exact remaining total and a compact
  supercritical mean. Approximate completions do not imply exact carries.
- The carry lattice is equivalent to terminal oddness and hence all
  intermediate exact valuations. The `O(L)` window requires actual path
  guards, logarithmic depth, and leading endpoint size `O(N)`.
- No-Haar periodization is proved only for means at least two. The
  critical endpoint uses absolute continuity forced by hypothetical
  Haar periodization. No extension below two is asserted.
- The logarithmic conductor extension uses a realizable padded source.
  Boundary nondecay below mean two is a positive-density subsequence
  statement for a fixed rational mean; it does not cover arbitrary
  lacunary lengths. Every-length bounded-loss nondecay requires means at
  least two. The Fejer band requires means strictly above two.
- The growing-mean example does not refute the compact-mean linear-slack
  target. The renewal argument's truncated-boundary gap is a limitation
  of the available proof, not a disproof of that target.

The root ran all three exact drivers in the production worktree. The
recorded ranges check finite identities, not the uniform conclusions by
sampling. Binary64 Fourier scans remain diagnostic. The report preserves
the earlier labeled mathematical statements and frozen research files.

The independent review notes record separate checks of the main arguments
and transcription. Minor reference-type and `k=2` wording repairs were
applied during integration. This review is not external peer review,
formal verification, or a literature-priority assessment. The actual
all-index residual descent target and universal Collatz coverage remain open.
