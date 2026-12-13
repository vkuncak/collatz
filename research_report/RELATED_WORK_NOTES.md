# Related work on verification and return maps

[Part X, §79](sections/shifted_sampling.tex) relates the shift to Williams's coordinates. [§80](sections/prefix_verification.tex) compares Hercher's adjacent-run identity with Roosendaal's and Barina's sieves. [§81](sections/verification_cost.tex) distinguishes the two levels of trust in Lean and reviews the lookahead correction in Angeltveit's implementation and the false set identity in Ansari's §3. [The mask files and arithmetic](../research_directions/certified-prefix-2026-12-12/BARINA.md) and [matched timings](../research_directions/certified-prefix-2026-12-12/COST.md) preserve the evidence behind these comparisons.

## Related-work integration status — 8 December 2026

This revision integrates the dyadic and holomorphic related work into the
report sources through
[classical_connections.tex](sections/classical_connections.tex) and
[complex_extensions.tex](sections/complex_extensions.tex), both included by
[main.tex](main.tex). The original review and its historical inspection
record remain in
[the dyadic and holomorphic related-work component](../research_directions/related-work-dyadic-holomorphic-2026-12-08/README.md).
Compilation and report validation are recorded in
[report_validation.json](report_validation.json).

## Placement and editorial decisions

| Implemented report location | Integrated content |
|---|---|
| [classical_connections.tex](sections/classical_connections.tex), `classical:clocks` | Bernstein 1994 attribution, inverse-series orientation, ordinary/shortcut clock conversion, and the direction from rational codes to rational states. |
| [classical_connections.tex](sections/classical_connections.tex), `classical:cycles` | Lagarias 1990's rational periodic-state parametrization, least-period qualification, reduced denominators, and the actual source cylinder. |
| [classical_connections.tex](sections/classical_connections.tex), `classical:completions` | The extra terminal oddness bit and the relationship between periodic anchors and chronological rational completions. |
| [classical_connections.tex](sections/classical_connections.tex), `classical:least-representative` | The proved comparison with Lagarias 1985, Theorem E: `N_r` is the least cylinder representative at its first coefficient crossing, with the theorem's threshold retained. |
| [classical_connections.tex](sections/classical_connections.tex), `classical:counting` | What density and numerator-counting results leave unresolved, including the modulus restrictions in Lagarias 1990. |
| [complex_extensions.tex](sections/complex_extensions.tex), `holo:cosine` and `holo:examples` | Chamberland's cosine interpolation, exact integer derivatives, local remainder, attracting-cycle scope, and the nonreal family converging to zero. |
| [complex_extensions.tex](sections/complex_extensions.tex), `holo:modified` and `holo:nonuniqueness` | The specified Letherman-Schleicher-Wood/Schleicher extension, wandering-domain implication, interpolation freedom, and incompatibility with the rational parity extension in the real topology. |
| [complex_extensions.tex](sections/complex_extensions.tex), `holo:explorer` and figure `holo:portraits` | The offline explorer, finite numerical portraits, recorded validation, and limits of numerical classification. |
| [critical_reassessment.tex](sections/critical_reassessment.tex), `reassess:ranking` and `reassess:comparison` | The relative research role of the complex route, the finite source/carry task, and the broader safe crossing objective. |

The report bibliography [references.bib](references.bib) now contains
`bernstein1994noniterative`, `chamberland1996continuous`,
`letherman1999holomorphic`, `schleicher2010entire`, and
`eremenko1989iteration` alongside `lagarias1985`, `bernstein1996`,
and `lagarias1990cycles`. The component's original
[reference additions](../research_directions/related-work-dyadic-holomorphic-2026-12-08/references.bib)
remain part of the historical review record.
The 1985 article's full title is *The 3x+1 Problem and Its Generalizations*.

## Integrated related-work summary and source cautions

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

[complex-explorer/index.html](../complex-explorer/index.html) is the
self-contained offline explorer for `F` and `G` described in the integrated
section `holo:explorer`. It permits zooming, panning, finite orbit inspection,
and PNG export. Its classifications are finite numerical observations,
with explicit excursion and precision limits. Figure `holo:portraits`
uses its shared mathematical kernel; the
[validation record](../complex-explorer/VALIDATION.md) states the checks
and their limits. The [earlier standalone snapshot](https://github.com/vkuncak/collatz/blob/18938a3122345f6ff31ffd01f0bef65365ba19bd/complex-explorer/index.html)
provides the historical companion reference. The explorer is an explanatory
companion, not proof evidence.

## Integration and validation record

This revision incorporates the new sections and bibliography into the report
sources. Compilation results and build checks belong to
[report_validation.json](report_validation.json); that record determines the
status of a generated PDF. Source citations and the provenance manifest are
maintained with the revision under the report's build instructions.
Historical source hashes and inspection records retain their historical
meaning. The unrecovered late-session claims remain research leads and are
not promoted into the established theorem set by this integration.
