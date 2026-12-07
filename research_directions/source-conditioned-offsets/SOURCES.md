# Sources, inherited inputs, and scope

## Previously established project inputs

- The fixed-total nonnegative damping and all-conductor estimates are in
  `research_directions/first-passage-offsets/UNIFORM_RENEWAL_PROOF.md` and
  `CONDUCTOR_COROLLARY.md`, merged in PR #10. They are ordinary project
  proofs with assistant review, not new formal Lean results.
- The exact source filter is in that component's `SOURCE_FILTER.md`.
- The residual checkpoint and parameter isometry are in
  `collatz_ordinal/actual_parity/structure/STRUCTURE.md`.
- The initial even-run estimate used only in the residual resonance
  specialization is the already proved constant-run bound
  `p173effrun:run`, at time zero. It gives `v_2(H_r)=O(r)` and ultimately
  uses the attributed Yu logarithmic-form theorem. The general cylinder,
  real-offset, and source-distribution results do not require this input.

## Tao's renewal method

Terence Tao, *Almost all orbits of the Collatz map attain almost bounded
values*, Forum of Mathematics, Pi 10 (2022), e12.

- DOI: https://doi.org/10.1017/fmp.2022.8
- Corrected arXiv v7, 16 July 2026:
  https://arxiv.org/html/1909.03562v7

The earlier component imports that version's deterministic triangle lemma
and proves its uniform probabilistic extension. The logarithmic-source
precision theorem in this continuation uses the resulting nonnegative
damping estimate and explicitly removes the pair factors affected by the
source condition. It does not assume that an arbitrary rare event preserves
an oscillatory estimate.

## Random affine recursion background

Wim Vervaat, *On a stochastic difference equation and a representation of
non-negative infinitely divisible random variables*, Advances in Applied
Probability 11(4) (1979), 750–783.

- DOI: https://doi.org/10.2307/1426858
- Publisher record:
  https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/on-a-stochastic-difference-equation-and-a-representation-of-nonnegative-infinitely-divisible-random-variables/AD248DEAF9EDF29CA2425B5613F581DF

The publisher abstract relates affine stochastic recursions, their
distributional fixed-point equations, and convergent random series. The
1979 publication date is distinct from the publisher's later online date.

Persi Diaconis and David Freedman, *Iterated Random Functions*, SIAM Review
41(1) (1999), 45–76.

- DOI and publisher: https://doi.org/10.1137/S0036144598338446
- Public author preprint, dated 3 May 1998:
  https://www.stat.berkeley.edu/~census/511.pdf

The inspected author text discusses forward and backward random iteration,
average logarithmic contraction, and stationary affine laws. These sources
are background attribution. The specific geometric-series convergence,
fractional moments, non-atomicity, moment threshold, and fixed-total
approximation in this continuation are proved explicitly, without importing
a general perpetuity theorem or a tail asymptotic.

## Classical stopping-time mechanism

The elementary ensemble-descent corollary uses the classical parity-cylinder
and affine-threshold mechanism of Riho Terras (1976) and the density-one
stopping-time context of Terras and C. J. Everett (1977), already developed
in the report's background. The precise original theorem references and
primary URLs are recorded in `EXACT_SOURCE_DESCENT.md`. The new calculation
is organized for a finite fixed-composition ensemble and a partial source
cylinder; it makes no improvement or priority claim for natural-density
Collatz descent.

## Review boundary

No literature-priority claim is made. Independent assistant mathematical
passes, exact finite arithmetic controls, external peer review, and formal
verification are different forms of evidence. The first two are recorded
for this continuation; the latter two are not claimed.
