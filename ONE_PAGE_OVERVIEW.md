# Collatz and ordinals

*One-page research overview | Cycles 1-12 | 6 December 2026*

We have a sound framework for producing finite first-descent certificates, with larger infinite families it can recognize. Universal Collatz coverage and a new numerical counterexample bound have not been established. "New coverage" means new relative to our previous selectors; literature novelty is unestablished.

## What is proved

**Exact guarded descent.** For the shortcut map C(n) = n/2 for even n and (3n+1)/2 for odd n, certificates prove C^k(n) < n for finite k > 0. They retain the original target, parity residues, cutoffs, and maximal-run endpoint bits. [1]

**Independent termination of proof search.** Each fixed hierarchy tier returns a certificate or an explicit gap without assuming Collatz. Every fixed tier is incomplete; explicit infinite families have arbitrarily high exact minimum tiers. [1]

**Ordinal calibration and formal clipping.** The arbitrary-reset call abstraction has exact height ω². Restricting setup to y ≤ n² gives exact natural ranks and height ω. Lean now proves that actual maximal phases and their retained-target clipped endpoints satisfy this bound. These are dependency ranks, not a universally decreasing Collatz rank. [1,2]

**Broader infinite families.** The latest parser permits an even connector and a direct alternating tail, preserves earlier successes, and has a proved K < 39B bound, with B = bitlength(n) and connector length b ≤ B. Named classes have exact frozen tiers. A newly accepted subset has natural density approximately 9.27940813569 × 10^-8. This measures first-descent acceptance; it is not a convergence-density theorem. [3]

## A concrete whole-class theorem

Every positive n ≡ 7,571,451 (mod 2^24) satisfies

C^24(n) = (3^15 n + 40,690,711) / 2^24 < n.

The least member reaches 6,475,573. The whole class has exact frozen tier four and is outside the preceding public selector. This is an infinite first-descent theorem; it does not alone prove convergence of every class member. [3]

## Counterexamples: what the results imply

A least nonterminating or divergent start cannot have first descent: any smaller value reached would be a smaller counterexample. Our classes therefore exclude candidates for that least start. They do not yet cover a larger contiguous interval. The recorded exhaustive audit remains 2 ≤ n ≤ 100,000; strong induction gives convergence through 100,000. For comparison, Barina's published 2025 computation covers n < 2^71 (about 2.36 × 10^21), already far beyond our local audit. [4,5]

## Verification and the remaining work

**Evidence:** 246 recorded Python test groups; 464 audited Lean declarations (378 theorems, 86 definitions). Lean works under the stated SetTheory V and upstream bootstrap assumptions. The new family/density proofs are not all kernel checked. [1-3]

**Open:** universal coverage; executable-to-Lean refinement; and residual inputs needing further connectors. A reviewed finite bound for a supplied number of tails, with bounded connectors, is ready for the next parser. A numerical-bound advance would require a complete interval coverage certificate with every gap resolved. [1,3]

## Sources

- [1] [Consolidated report](https://github.com/vkuncak/collatz/blob/d9f483f41a328feb99dc73b351410ef6ab70a26a/Collatz_Ordinal_Research_Report.md)
- [2] [Formal phases and clipping](https://github.com/vkuncak/collatz/blob/d9f483f41a328feb99dc73b351410ef6ab70a26a/collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md)
- [3] [Cycle-12 checkpoint](https://github.com/vkuncak/collatz/blob/d9f483f41a328feb99dc73b351410ef6ab70a26a/CHECKPOINT_CYCLE12.md)
- [4] [Exhaustive audit](https://github.com/vkuncak/collatz/blob/d9f483f41a328feb99dc73b351410ef6ab70a26a/collatz_ordinal/arithmetic/experiment_results.json)
- [5] [Barina (2025), DOI: 10.1007/s11227-025-07337-0](https://doi.org/10.1007/s11227-025-07337-0)

The published comparison is a benchmark, not a claim of the latest record.
See [COUNTEREXAMPLE_BOUNDS.md](COUNTEREXAMPLE_BOUNDS.md) for the precise logical distinction and dated external-status notes.
