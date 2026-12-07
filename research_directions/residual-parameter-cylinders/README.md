# Residual parameter cylinders and the missing exact carry test

This branch concerns only actual residual carry exclusion. Its baseline is
c4fe56e9e301c65a839e419c111017dfa440881a. It changes no report files.

The explicit inverse of the known nested-power checkpoint map identifies the
parameter precision of an odd-word source cylinder. It gives no amplification
of source precision. Small ordinary parameter height supplies a selector only
if a separate height bound for the inverse cylinder representative is proved.

A small-step interpolation lemma explains a concrete limitation of relaxed
prefix–suffix carry intervals: at the last noncrossing total, every target in
such an interval has a guarded formal completion less than one third above it.
Seven exact examples retain the original residual source, original threshold,
an actual initial prefix, all formal guards, and a genuinely actual reconstructed
suffix. Each still fails the complete source filter. They are not actual
surviving deficient words.

Files:

- PARAMETER_CYLINDERS_AND_CARRY_PRECISION.md: proofs, baseline comparison,
  finite witnesses, and the remaining arithmetic requirement.
- parameter_cylinders.tex: self-contained report-ready fragment; not integrated.
- verify_parameter_cylinders.py: exact independent controls and witness replay.
- receipt.json: complete run-length encoded words, exact gaps, inverse classes,
  and verification counts.

Run from the repository root:

    python research_directions/residual-parameter-cylinders/verify_parameter_cylinders.py

There is no commit, push, new uniform descent theorem, or claim of a new
parameter-isometry theorem in this work.
