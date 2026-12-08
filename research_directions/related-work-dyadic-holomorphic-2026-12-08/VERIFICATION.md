# Review and verification record — 8 December 2026

This record accompanies the [related-work review](README.md). Its purpose
is to distinguish primary-source reading, independent mathematical
comparisons, and repository integrity checks from stronger validation that
was not performed.

## Repository baseline and scope

The review began at recovery commit
`e233cd99b644b1af21c5cf280910b0e2f9b7a3fa`. Recovery PR #23 was subsequently
merged into `main` at `aaed0ada5624b7d277565f00198ab4b1d4b0aff3`, the base for
this proposed update.

The new material consists of the component reviews, their synthesis and
bibliography additions, the prepared report integration note, and a
continuation entry. The existing report PDF, its frozen source manifest,
research implementations, formal artifacts, and historical receipts are
preserved. The report integration note has not been incorporated into a
new PDF build.

## Primary sources and mathematical review

- **Bernstein 1994:** checked the non-iterative statement, iteration
  convention, inverse-series direction, and the distinction between a
  rational parity code and the denominator-three condition for the positive
  integer conjecture. The review supplies the clock conversion and its own
  finite-prefix/remainder derivations.
- **Bernstein–Lagarias 1996:** checked the direction of the conjugacy and
  which map is iterated in the paper's finite-permutation study. The printed
  parameter-normalization statement was checked against its displayed
  formulas; the review records an explicit modulo-four calculation and
  limits the resulting warning to that normalization claim.
- **Lagarias 1985:** checked the definition of admissible parity words and
  the large-length qualification in Theorem E. The comparison with
  `N_r=2^L-1` is a derivation for this project. It neither supplies the
  theorem's numerical cutoff nor asserts that a first coefficient crossing
  must exist for every source.
- **Lagarias 1990:** the complete primary-paper scan, all 21 printed pages,
  was visually examined. The review checks cycle parametrization, reduced
  denominator conventions, and the hypotheses of the counting theorems.
  Its source-cylinder and terminal-oddness conditions are derived in the
  project's conventions.
- **Real and holomorphic extensions:** checked Chamberland's map and the
  specified modified map displayed in Schleicher's survey. The
  Letherman–Schleicher–Wood publisher abstract was available; the full
  original paper was not recovered in this round. Accordingly the note
  attributes the stated global consequences at the supported scope and
  does not invent a theorem number or a result for an arbitrary
  interpolation. Exact derivatives and nonreal examples are derived in
  the note itself.

The component reviews received a second mathematical reading within this
authoring round. The passes checked notation, signs, iteration clocks,
actualness, reduced denominators, first-representative qualifications, and
the difference between dyadic and ordinary real/complex topology. They
also checked the comparison with the existing residual source and original
descent target. This is internal review, not external peer review or formal
verification.

The main conclusions remain conditional where appropriate. In particular,
the literature review does not prove the source-selected terminal carry
exclusion, establish uniform residual descent, or recover the unrecorded
late-session proofs described in `CONTINUATION.md`.

## Frozen-source integrity gate

The command

```sh
python research_report/check_sources.py
```

completed with exit code `0` and reported:

```text
Research snapshot: cf3019338266c720037660da2b5e70965ac04706
Verified 664 source hashes, including 256 cited paths.
Verified 188 recorded formal artifact hashes in 11 receipts.
Recorded audited Lean declarations: 464.
Integrity check only; no new Python research-test or Lean replay claim.
```

The working-tree inspection at this gate showed only the new review and
explorer files and the continuation edit. No existing report PDF, source
manifest, or formal artifact was modified. Local Markdown links, staged
whitespace, and credential-pattern checks are also part of the publication
gate; their results are recorded in the PR description.

No new Lean replay, report build, or broad research-test rerun was performed.
Those are unnecessary for preserving these documents and would not validate
the new mathematical comparisons on their own.

## Companion numerical explorer

The explorer is proposed separately in [PR #24](https://github.com/vkuncak/collatz/pull/24)
in the repository's `complex-explorer` subdirectory. Its code and validation
record are pinned at commit
[`18938a3122345f6ff31ffd01f0bef65365ba19bd`](https://github.com/vkuncak/collatz/tree/18938a3122345f6ff31ffd01f0bef65365ba19bd/complex-explorer).
The review does not depend on that code to establish a mathematical claim.

That validation covers independent high-precision formula evaluations,
integer samples, shared worker/main-thread calculations, parameter
propagation, and a DOM/canvas interaction harness. A real-browser layout
preview was unavailable. The plotted classifications are finite numerical
observations, with no certified escape or Julia-set classification.
