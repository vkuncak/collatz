# Source-conditioned offsets and integer representatives

Branch: `research/source-conditioned-offsets`.
Base: main after merged PR #10,
`e46fe75db528d572a436bb15ef6d7ce01d91e9d9`.

This continuation studies how much of the exact starting integer can be
retained in the fixed-total offset analysis. It also transfers the analytic
estimates to the ordinary size of the integer source representative. A
complete source filter still selects at most one word; none of the results
below proves the residual balance bound or the Collatz conjecture.

## Established results and their roles

| Result | Role |
|---|---|
| Exact partial-source factorization | A dyadic source cylinder leaves a uniform positive composition after subtracting the already forced prefix and the censored division budget. Its offset differs by an explicit deterministic translation. |
| Surviving Fourier depth | Cancellation and concentration hold through every conductor supported by the remaining word, with no loss from the rarity of the cylinder. A linear amount of source information can be retained uniformly. |
| Full depth after logarithmic source precision | Deleting only the affected pair factors in the nonnegative damping proof preserves every original conductor when the number of prescribed source bits is at most a fixed multiple of log(n+1). |
| Equidistribution of integer source representatives | The least positive odd source residues, normalized by their exact modulus, have circular interval discrepancy smaller than every fixed inverse power of the word length. After a general partial filter, the statement applies to an explicitly wrapped source coordinate; logarithmic precision also preserves the unwrapped statement. |
| Elementary ensemble descent | Injectivity and a deterministic offset bound give an explicit exponential bound for the fraction of representatives that fail to descend after the prescribed word. It remains exponential after a sufficiently small linear number of source bits is fixed, and does not require Fourier estimates. |
| Integer endpoint windows | Modular progression bounds control the joint event of integer admissibility and a short endpoint window. They do not assert a probability law after a complete source filter. |
| Uniform real fractional moments | Fixed-total offsets have a bounded positive fractional moment and exponentially small truncation tails, uniformly on compact mean intervals above log_2(3). |
| Real resonance profile | The real offset has a quantitative limiting perpetuity law, with characteristic-function error O(log^2(m+1)/m). This law describes a family of deep ternary resonances, including an exact specialization to the residual source. |
| Explicit boundaries | A 400-step example retains 300 free valuations but has a primitive full-conductor coefficient greater than 0.9999. The remaining division budget explains this obstruction. The real limit has infinite mean at geometric mean two. |

The arithmetic and analytic deductions have written proofs and separate
assistant review records. They are results established in this project,
without a literature-priority or external peer-review claim. Classical
random affine recursion background is attributed in `SOURCES.md`; the
particular convergence and moment arguments used here are proved directly.

## The remaining pointwise problem

For a fiber of size `M0`, a probability bound `C_A m^(-A)` gives a word
count bound `C_A M0 m^(-A)`. The fiber size is exponential when its adjusted
mean stays in a compact subset of `(1,infinity)`. Thus arbitrary fixed
polynomial decay does not by itself rule out the single word selected by
all source bits. The constants cannot be ignored by choosing `A` as a
function of the word length.

The next arithmetic target is a certificate for the actual residual source,
or an estimate for a specific bad event with enough precision to rule out
one surviving word. It must preserve the actual path guards and the source
congruence. The new source-distribution results provide exact coordinates
and a quantitative baseline for assessing that transfer; they do not prove
that the residual source behaves like a random representative.

## Organization

The main report gives the cylinder definitions, source-distribution
statements, their arithmetic consequences, and the explicit conductor
boundary. The moment, convergence, discrepancy, and progression proofs
are collected in an appendix. The final main section retains the precise
actual-family and universal-coverage objectives.

The component's exact finite checkers and review files are listed in
`artifact_manifest.json`. Finite controls check algebraic identities and
normalizations; the uniform statements rest on their proofs. No new Lean
declaration or replay of the historical Lean suite is claimed.

## Exact finite controls

From the repository root:

```sh
python3 research_directions/source-conditioned-offsets/verify_partial_conditioning.py
python3 research_directions/source-conditioned-offsets/verify_real_profile.py
python3 research_directions/source-conditioned-offsets/verify_source_equidistribution.py
```

The three JSON receipts state their exact finite ranges. The partial-source
and source-representative audits overlap; their counts are not a count of
distinct tested Collatz inputs. No additional test is needed for the direct
ensemble-descent bound, whose proof uses a termwise geometric series, source
injectivity, the binomial-mode inequality, and the exact cylinder mass.
