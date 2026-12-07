# Actual parity continuation

Date: 7 December 2026. Starting unmerged commit:
`5ff0e254668bd54e5710990de82f6b942b3b8e3d`.
Branch: `research/arithmetic-reductions`.

## Established outcome

The residual input is `N_r=2^L_r-1`, with `L_r=2*3^r+1`.
This continuation studies its actual itinerary. It establishes a
canonical checkpoint, an exact classifier for its finite parity tails,
a sufficient linear-time descent criterion, and a uniform restriction
on repetitions of expanding words. Exact computations now reach `r=12`.
The proposed odd-count criterion is not proved for every index.

### 1. Normalize the forced initial word

The actual initial word is `1^L 010001` for odd `r`, and
`1^L 010010` for even `r`. Both reach

\[
H_r=\frac{3^{L_r+2}+c_r}{64},\qquad
c_r=29\ (r\text{ odd}),\quad c_r=13\ (r\text{ even}),
\]

at exactly `L_r+6` steps with `L_r+2` odd steps. No coefficient
crossing has yet occurred. Let `A_r(q)` be the number of odd steps
in the next `q` actual shortcut steps from `H_r`.

The exact remaining coefficient comparison is

\[
2^{L_r+6+q}>3^{L_r+2+A_r(q)}.
\]

### 2. State a concrete sufficient target

The implication

\[
\boxed{A_r(4L_r)\le\lfloor17L_r/8\rfloor
\quad\Longrightarrow\quad
\text{first actual descent by time }5L_r+6}
\]

is proved for every residual index. The coefficient comparison uses
`3^25<2^40`; the passage to actual descent uses the preceding
first-crossing theorem, with exact treatment of its finite exceptions.

The count inequality passes all twelve tested indices. It is a proposed
uniform target, not an assumption or a proved all-index result.
The narrower half-balance condition at length `3L_r` fails at
`r=4,6,7,8,9,11`. In particular, `r=6` disproves a universal
coefficient-crossing deadline of `4L_r+6`.

### 3. Classify actual finite tails exactly

On either branch `r=2u+epsilon`, the checkpoint map is a bijective
2-adic isometry:

\[
v_2(\mathcal H_\epsilon(u)-\mathcal H_\epsilon(v))=v_2(u-v).
\]

Every binary word of length `q` therefore occurs as an actual canonical
tail prefix on exactly one class of `u` modulo `2^q`. The classifier
has an explicit binary lift and a modular evaluator; neither constructs
the enormous residual input.

This is also a precise limitation on a search that chooses parity bits:
each chosen lift changes the original parameter and its initial growth.
The infinite all-odd branch has a 2-adic parameter that is not a
nonnegative integer. Exact binomial counts at fixed precision do not
prove a bound for every integer parameter at length `4L_r`.

### 4. Exclude excessively repeated expanding words

If the actual canonical tail starts with `V^k`, where `V` is any
nonempty expanding parity word, then

\[
k<2\cdot10^{16}(r+1).
\]

The constant is uniform in `V`, even when the word depends on `r`.
The proof applies Yu's original theorem at the prime two and retains
the word's height before eliminating its length. It does not restrict
irregular tails enough to prove crossing.

## Proofs and executable evidence

| Component | Contents |
|---|---|
| [structure/STRUCTURE.md](structure/STRUCTURE.md) | Checkpoint guards, isometry, exact word classes, modular lifting, maximal-phase frequencies, and scope of infinite lifting. |
| [forward_bounds/FORWARD_BOUNDS.md](forward_bounds/FORWARD_BOUNDS.md) | Linear sufficient target, finite exceptions, the failed narrower trial, and a sharper forced-prefix offset bound. |
| [forward_bounds/PUMPS.md](forward_bounds/PUMPS.md) | Uniform expanding-word repetition theorem and the complete prime-two specialization of Yu. |
| [computation/RESULTS.md](computation/RESULTS.md) | Exact trajectories, crossing and descent events, and finite balance counts. |
| [computation/PREFIXES.md](computation/PREFIXES.md) | The first 256 actual parity bits after each of the twelve canonical checkpoints. |
| [proof_review.json](proof_review.json) | Independent ordinary-proof reviews and the checks actually executed. |
| [artifact_manifest.json](artifact_manifest.json) | Frozen component artifacts and explicit older repository dependencies. |

The new cases include:

| r | Input bit length L_r | First crossing and descent time | Odd steps | A_r(4L_r) |
|---:|---:|---:|---:|---:|
| 9 | 39,367 | 151,442 | 95,549 | 78,726 |
| 10 | 118,099 | 448,733 | 283,119 | 236,080 |
| 11 | 354,295 | 1,357,031 | 856,191 | 709,137 |
| 12 | 1,062,883 | 4,044,912 | 2,552,055 | 2,123,480 |

For `r=12`, the integer margin in the proposed target is
`17L_r-8A_r(4L_r)=1,081,171`.

## Reproduction

From the repository root:

```sh
python3 collatz_ordinal/actual_parity/structure/structure.py
python3 collatz_ordinal/actual_parity/forward_bounds/verify_forward.py
python3 collatz_ordinal/actual_parity/computation/trajectories.py --reuse
```

The first two use only the Python standard library. The third requires
a C++17 compiler and GMP. With `--reuse`, it checks stored engine receipts,
the compressed actual words and checkpoint files, independent elementary
replays for `r<=8`, and the existing first-crossing hashes. Omit `--reuse`
to recompute the trajectories; the largest recorded case took about
77 seconds on the original environment. Time and step limits are explicit.

To extract an actual parity word or inspect its maximal runs:

```sh
python3 collatz_ordinal/actual_parity/computation/read_trace.py bits --r 12 --canonical --length 256
python3 collatz_ordinal/actual_parity/computation/read_trace.py runs --r 12 --start 0 --length 20
```

The gzip trace format and exact hashes are documented in the computation
note. Full prefixes through the `4L_r` tail window are stored; the final
maximal phase can extend slightly beyond that checkpoint.

## Remaining proof obligation

Prove the proposed bound on `A_r(4L_r)` uniformly, or replace it by
another actual-tail estimate that forces the exact coefficient comparison
within the previously proved budget. The needed input must control the
actual word for the fixed ordinary integer parameter. Fixed-precision
equidistribution and the ability to select a different parameter for each
desired word do not provide that control.

No all-index parity theorem, universal residual reduction, new contiguous
verification interval, or new Lean declaration is claimed. No older
research source outside this component is changed.
