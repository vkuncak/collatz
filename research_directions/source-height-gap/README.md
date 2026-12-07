# Source height, target debt, and Fourier boundaries

This continuation starts at merged main
`2a4ca74f9cdd9ba2f9597ccfec531d0c6ff0a672` (PR #11).
Its branch is `research/source-height-gap`. It uses the exact source-cylinder,
real-profile, and fixed-total Fourier results already on main.

## What this component establishes

1. **Ordinary height is an exact source selector.** If the retained source
   precision is its binary length, adding the ordinary height restriction
   selects precisely the prescribed integer. The event contains zero or one
   composition, with its exact conditional mass. A growing mean-two family
   shows why a uniform discrepancy bound cannot beat this granularity.
2. **The original descent target has a measurable remaining cost.** The
   censored restart has an exact no-descent product bound and ordered-offset
   test. A supercritical adjusted mean can pay only part of this cost. The
   apparent gain from the minimal cutoff odd count reproduces the existing
   balance margin; it does not establish a new residual descent range.
3. **Fixed-total real moments can be calculated exactly.** The first moment
   is a difference of binomial tails. At total twice the word length it is
   asymptotic to `sqrt(pi*n)/2 - 1`, with a Gaussian transition window.
   A triangular rational generating-function recurrence computes higher
   polynomial moments. These are ensemble quantities, not ranking measures.
4. **The real law has exact small-tail scaling and full support.** Finite
   compositions satisfy an exact tail-count identity and quantitative
   approximate-completion bounds. The fair greedy support construction is
   credited to rStation paper 19, version 2, Section 9.1. The adaptations
   retain general supercritical means and finite total conditioning.
5. **The terminal integer carry remains an arithmetic condition.** Exact
   terminal integrality is a specified lattice of real offsets. Actual
   no-descent guards reduce this to `O(L)` carries near coefficient crossing.
   Coarse real support or non-atomicity does not exclude those exact values.
6. **The Fourier range has both a positive extension and sharp limits.**
   Arbitrary polynomial primitive decay extends through `m + O(log m)`
   conductor digits. Near the division-budget boundary there are proved
   resonances, with different quantifiers for means below, at, and above two.
   A fixed compact mean interval is necessary in a proposed linear-slack
   extension. The extension with fixed positive linear slack is still open.

These conclusions do not prove uniform descent for the residual family,
the all-index valuation target, or the Collatz conjecture. No literature
priority or new formal verification is claimed.

## Reading order

- [HEIGHT_SELECTION_AND_TARGET_DEBT.md](HEIGHT_SELECTION_AND_TARGET_DEBT.md)
  explains the pointwise problem and the actual residual example.
- [EXACT_REAL_MEAN.md](EXACT_REAL_MEAN.md) proves the first-moment formula,
  its regimes, and the smaller explicit resonance certificate.
- [SMALL_TAIL_AND_CARRY.md](SMALL_TAIL_AND_CARRY.md) proves exact finite
  tails, support bounds, and the terminal-carry interface.
- [NON_HAAR_PERIODIZATION.md](NON_HAAR_PERIODIZATION.md) treats the critical
  mean-two endpoint of the periodization obstruction.
- [DEEP_CONDUCTORS.md](DEEP_CONDUCTORS.md) assembles the Fourier range and
  identifies the still-unproved renewal extension.
- [SOURCES.md](SOURCES.md) records dependencies and attribution.

The independent ordinary-mathematics reviews and the root integration
review are indexed by [proof_review.json](proof_review.json).
They are internal assistant reviews, not external peer review or Lean proofs.

## Reproduce the finite arithmetic controls

From the repository root:

```sh
python3 research_directions/source-height-gap/check_height_debt_boundaries.py
python3 research_directions/source-height-gap/verify_real_mean.py
python3 research_directions/source-height-gap/verify_small_tail.py
```

The receipts distinguish exact integer/rational controls from the written
infinite proofs. They do not extend the verified Collatz range.

`probe_deep_characters.py` is an optional binary64 diagnostic. It compares
the composition recurrence with 480 direct finite sums, then samples a
restricted set of frequencies. Its output is not a certified Fourier bound.
`deep_character_negative_scans.json` records further exploratory samples;
no theorem depends on those samples or on a search over all frequencies.

## Immediate remaining objective

For the actual odd checkpoint `y0`, jointly retain its partial source
congruence, the ordinary-height selector, the deficient-total range, every
actual path guard, and the original descent target `N`. Prove an exact
incompatibility or a bad-word count strictly below one. Near crossing,
the terminal-carry window supplies a finite arithmetic interface; away
from crossing it can be much larger. The available ensemble estimates
do not yet provide this exclusion.

The separate orbit-sparsity and inverse-code literature reconstruction is
maintained on `research/orbit-code-separation`, stacked after this branch.
Its proofs concern a different forward/inverse interface and are not
dependencies of this component.
