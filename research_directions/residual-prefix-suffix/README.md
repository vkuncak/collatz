# Residual prefix–suffix bridges

This component studies the first task only: exclude the remaining terminal
carries for the prescribed residual source, retaining the original target
and every actual no-descent guard.

The main outcome is an exact **frontier theorem for bounded suffix pruning**.
At the last noncrossing total, a depth-`k` backward relaxation using the
actual forward prefix, original barriers, exact suffix lifts, and sharp
middle extrema can exclude at most

`1 + ceil(Gamma_n (7k-1)/6)`

additional odd endpoints beyond its real interval and terminal nondivisibility
by three, provided `n-p>=7k+1`. An explicit inverse rule with valuations in
`{2,3,4,5}` supplies surviving branches throughout the interior. When
`k=o(n-p)`, order `n-p` relaxed endpoints remain. This limits this specified
relaxation; it does not limit stronger source-specific arithmetic tests.

The component also gives a complete middle-numerator criterion, a monotone
backward branching interval, and a forward greedy decoder. The complete
source-specialized forward decoder is trajectory replay. A nine-node exact
certificate excludes one finite carry beyond the elementary filters, but
there is no uniform carry exclusion or all-index descent claim.

## Files

| File | Purpose |
|---|---|
| `PREFIX_SUFFIX_BRIDGES.md` | Self-contained proof note, scope, finite tables, and reconciliation recommendation. |
| `prefix_suffix_frontier.tex` | TeX fragment for possible later integration; no report was edited. |
| `verify_prefix_suffix.py` | Exact standard-library driver; no floating-point decisions. |
| `prefix_suffix_receipt.json` | Driver hash, 802,773 assertions, exhaustive spectra, actual controls, and candidate tables. |
| `r4_J73_rejection_certificate.json` | Complete nine-node carry rejection tree beyond the interval and terminal modulo-three filters. |
| `r4_J71_bridge_witness.json` | A retained depth-nine suffix with an explicitly unresolved middle. |
| `PARAMETER_PATH_CROSS_REVIEW.md` | Independent review of the sibling coordinate-path proof and shared formal false positive. |
| `parameter_path_cross_review_receipt.json` | Exact independent reconstruction of that shared witness. |
| `verify_parameter_path_review.py` | Independent shared-witness reconstruction; accepts an explicit sibling receipt path. |
| `SLACK_PROFILE_CROSS_REVIEW.md` | Independent proof review of the sparse-slack theorem, spike family, complexity example, and fixed-modulus saturation. |

## Reproduction

From the repository root:

```bash
python research_directions/residual-prefix-suffix/verify_prefix_suffix.py
```

The driver regenerates the main receipt and rejection certificate. Its
standard run takes about 25 seconds in the checked workspace. It enumerates
small formal classes independently of the recursion, checks genuine actual
survivor controls, and tests `r=4,...,7` at totals `U_n` and `U_n-1` with
short and half-length known prefixes. It separates the elementary terminal
modulo-three exclusions from genuine additional backward exclusions. No
tested candidate search reaches its node limit; a future limit hit is
reported as unresolved.

A focused probe is available:

```bash
python research_directions/residual-prefix-suffix/verify_prefix_suffix.py --probe --r 4 5 --p 16 --depth 9
```

Use `--p -1` for the half-length known prefix. The bounds and controls retain
the original `N=2^L-1`. Full trajectory calculations occur only in the
explicit actual-survivor controls; the candidate experiments use only their
selected known prefix and the reverse arithmetic tests.

In an integrated tree, reproduce the independent shared-witness review with:

```bash
python research_directions/residual-prefix-suffix/verify_parameter_path_review.py
```

In an isolated worktree, pass `--receipt PATH` pointing to the sibling
parameter-cylinder receipt. The optional `--output PATH` selects the review
receipt destination. This script imports no sibling verification code.

Baseline: `c4fe56e9e301c65a839e419c111017dfa440881a`. This component adds
new research files only; it does not edit the baseline report or claim
novelty for the existing carry-lifting and coefficient-barrier inputs.
