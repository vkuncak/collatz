# Related-work additions prepared on 8 December 2026

This is the requested integration note for the next report revision.
The complete review is in
[the dyadic and holomorphic related-work component](../research_directions/related-work-dyadic-holomorphic-2026-12-08/README.md).
The frozen report and PDF have not been regenerated for this note.

## Placement and editorial decisions

| Existing location | Addition |
|---|---|
| `sections/introduction.tex`, Published background and proof status | Credit Bernstein 1994 explicitly for the inverse parity series; distinguish dyadic coding from real/holomorphic interpolation. |
| `sections/background_dyadic.tex`, inverse series and rational periodic states | Add the 1994 ordinary-step convention, normalize to shortcut time, and retain the direction `Phi(rational codes) subset rational states`. |
| `sections/background_dyadic.tex`, rational periodic states | Identify Lagarias 1990, Theorem 2.1, as classification of periodic states; least period can divide the chosen word length. |
| `sections/actual_parity.tex` and the source-selection discussion | Add the proved comparison with Lagarias 1985, Theorem E: `N_r` is the least representative left unresolved at a sufficiently long first coefficient crossing. |
| A short related-work subsection near the dyadic background | Introduce Chamberland and Letherman-Schleicher-Wood, with their specific functions and exact theorem scopes. |
| `sections/limits_next_steps.tex` | Separate the wandering-domain strategy from the current finite source/carry objective; mention the incompatible modulus hypothesis in Lagarias 1990's distribution results. |

Existing bibliography keys `lagarias1985`, `bernstein1996`, and
`lagarias1990cycles` are already present. Additional entries are prepared in
[references.bib](../research_directions/related-work-dyadic-holomorphic-2026-12-08/references.bib).
The 1985 article's full title is *The 3x+1 Problem and Its Generalizations*.

## Prepared related-work text

The dyadic parity code and its inverse are classical. In the present
notation, `Q` sends a state to its shortcut parity sequence and `Phi=Q^{-1}`.
Bernstein's 1994 paper gives the explicit inverse series; its conjugacy
theorem uses the ordinary odd step `3n+1`, so its clock must be normalized
before importing a finite horizon. Bernstein-Lagarias (1996) uses the
shortcut convention and the binary shift directly. Its main
finite-permutation results concern iterates of the coding map `Phi`, not
iterates of the Collatz map. The proved rationality inclusion sends
rational codes to rational states; the reverse is the Periodicity
Conjecture. These results explain the report's inverse completion without
proving rationality of a prescribed integer's infinite code.

Lagarias (1990), Theorem 2.1, parametrizes rational periodic states by
repeating finite binary words. For a word with length `h`, odd count `s`,
and ordered numerator `B`, the point is `B/(2^h-3^s)`, with least period
dividing `h`. This classification does not imply that every rational
trajectory eventually becomes periodic. The present source condition is
exactly the condition that the prescribed source share the word's dyadic
cylinder; a complete odd valuation block additionally requires its
terminal oddness bit. Reduced denominators correspond to primitive
integer `3x+k` cycles. Counting rational completions does not establish
the coverage or descent of the selected source.

There is a particularly close predecessor to the report's source-selection
obstacle. Lagarias (1985), Theorem E, proves that a sufficiently long
admissible first-crossing word gives first descent for all members of its
cylinder except possibly the least member. The report's exact initial
checkpoint implies that, whenever `N_r=2^{L_r}-1` first crosses its
coefficient at time `k`, one has `k>L_r+6` and hence `N_r<2^k`.
Thus `N_r` is exactly that least member. This comparison is proved in the
review; it does not assert an actual exception, a finite crossing, or an
explicit value for Theorem E's threshold.

An alternative ambient space comes from the entire cosine interpolation

\[
F(z)=z+\tfrac14-(\tfrac z2+\tfrac14)\cos(\pi z)
\]

studied by Chamberland. At integers, its derivative is `1/2` or `3/2`,
so its derivative product along an integer prefix is exactly the report's
affine multiplier. This is a change of viewpoint, not an additional
source estimate. Letherman-Schleicher-Wood study modified entire
extensions; the specific map displayed by Schleicher is

\[
G(z)=F(z)+\pi^{-1}(\tfrac12-\cos(\pi z))\sin(\pi z).
\]

It preserves integer values while making every integer critical. The
cited construction puts every integer in the Fatou set, excludes
integers from Baker domains, and forces any non-eventually-periodic
integer into a wandering domain. Excluding such wandering domains would
exclude divergent integer trajectories, while possible additional
positive cycles require a separate argument. These are statements about
the specified extension; for raw `F`, the repelling fixed point `-1`
already prevents all-integer Fatou containment.

The parity-defined extension on odd-denominator rationals is different:
it cannot agree everywhere with a continuous real function, since its
even and odd rational branches are both dense in the real topology and
have different limiting values. For example, its value at `1/3` is `1`,
whereas the cosine interpolant gives `3/8`. Consequently rational periodic
anchors and complex attracting cycles cannot be interchanged.

## Companion visualization

[complex-explorer/index.html](https://github.com/vkuncak/collatz/blob/18938a3122345f6ff31ffd01f0bef65365ba19bd/complex-explorer/index.html), proposed in a separate PR, is a
self-contained offline explorer for `F` and `G`. It permits zooming,
panning, finite orbit inspection, and PNG export. Its classifications
are finite numerical observations, with explicit excursion and
precision limits. It is an explanatory companion, not proof evidence.

## Integration gate

When these additions are incorporated into the built report, update its
bibliography, source citations, provenance manifest, and report validation
record together, following the existing build instructions. Do not silently
rewrite historical source hashes or promote the unrecovered late-session
claims into the established theorem set.
