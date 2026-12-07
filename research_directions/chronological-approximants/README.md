# Chronological approximants and restrictions on prime factors

Date: 7 December 2026. Branch: `research/chronological-approximants`.

This direction studies arithmetic constraints on the chronological series
of a hypothetical nonrepeating positive Syracuse orbit. It is stacked on
the residual-carry continuation so that the combined report can be merged
in order. Its mathematical arguments do not use the new carry estimates.

## Results established

1. **Every fixed rank-two system at the three natural places has the same
   raw-sum obstruction.** For the primitive vector `(B_n,3^n)`, any fixed
   independent pair of forms at each of infinity, two and three has product
   bounded below by a positive constant. Merely replacing the original six
   fixed forms cannot provide the extra power of height needed by the
   Subspace Theorem. The statement does not cover moving forms, new places,
   extra coordinates, or changed approximants.
2. **Fixed periodic completions have exact reduced-height and error
   formulas.** For `R_n(c)=Q_n+c t_n`, the divisibilities of `d y_n+u`
   determine both the additional dyadic precision and ternary denominator
   cancellation. The full product is
   `P_n(c)=h_n |alpha-R_n(c)|/(y_0+R_n(c))`, when coordinate pairs at the
   fixed primes of `d` are included. Repeated actual copies of the block
   give the same rational approximant. A moving denominator cannot be
   discarded by silently adding moving places.
3. **A fixed finite prime set cannot support late adjacent shifted
   states.** The published Evertse--Schlickewei--Schmidt theorem implies
   finiteness of actual exits `a>=2` for which both `y+1` and `y'+1` are
   smooth over that set. Hence adjacent plateau cofactors must keep
   acquiring larger primes. For every fixed rational center `c=u/d>1`,
   the analogous result applies to `d y+u` and `d y'+u` at every odd step.
   These conclusions use neither real convergence nor algebraicity of
   the real limit.
4. **A related wave-minimum prime-support assertion has a short unit
   equation proof.** The defined prime set in Verger-Gaugry's 2026 paper
   contains the factors of both `mu+1` and `T(mu)`. The equation
   `3(mu+1)/2-T(mu)=1` removes the wave-height assumption for the assertion
   called Conjecture 3.2 there. This is an application of a classical
   theorem, with no priority claim and no Collatz conclusion.
5. **Formal Padé order does not certify specialized precision.** An exact
   type `[3/3]` example loses dyadic precision, including for the actual
   source `263`. General specialized error, coefficient and height bounds
   state what additional structure a successful construction must prove.

## Reading map

| File | Role |
| --- | --- |
| [ARITHMETIC_APPROXIMATION_EXTENSIONS.md](ARITHMETIC_APPROXIMATION_EXTENSIONS.md) | Fixed-form barrier; periodic centers; reduced product; conditional algebraic-target restriction; positive-center unit equation |
| [SHIFTED_STATE_S_UNITS.md](SHIFTED_STATE_S_UNITS.md) | Published theorem, checked nondegeneracy, exit and plateau consequences, wave-minimum comparison |
| [PADE_AUDIT.md](PADE_AUDIT.md) | Explicit precision counterexample and general error/height accounting |
| [SOURCES.md](SOURCES.md) | Primary-source attribution and the exact role of each imported result |
| [ROOT_REVIEW.md](ROOT_REVIEW.md), [S_UNIT_REVIEW.md](S_UNIT_REVIEW.md), [SECOND_S_UNIT_REVIEW.md](SECOND_S_UNIT_REVIEW.md) | Ordinary proof reviews; no claim of external peer review |
| [FIXED_FORMS_REVIEW.md](FIXED_FORMS_REVIEW.md), [PADE_REVIEW.md](PADE_REVIEW.md) | Additional independent checks of the approximation formulas and specialization bounds |

The approximation note uses `A_n` for the prefix numerator and `m_n` for
`2^{S_n}/3^n`. These are respectively `B_n` and `t_n` in the integrated
report and the shifted-state note.

The all-one defect, subtraction, and plateau identities are attributed
to rStation paper 168/v1 and reproved where used. The same series having
different real and dyadic values already occurs in Mahler's work for a
different map. Neither two-limit compatibility nor periodic completion
is presented as a new contradiction.

## Reproduction and scope

Run from this directory:

```sh
python3 verify_series_approximants.py
python3 verify_shifted_units.py --output shifted_units_receipt.json
```

The receipts describe exact finite controls for cancellation, local
products, repeated-block agreement, unit-equation nondegeneracy, and the
Padé examples. Some counts overlap; they are not independent tested
orbits. A finite real proxy is used for local-product controls. The
infinite real limit and the deep published theorems are not tested by
those computations. `artifact_manifest.json` freezes the source files
and receipts.

The unit theorem provides finiteness for a fixed prime set and a very
weak prime-support count, not a useful height or orbit-index rate.
The conditional Subspace-Theorem result assumes algebraicity of the
real limit; an extra approximation power saving would otherwise prove
transcendence, not exclude the orbit. Neither algebraicity, uniform
residual descent, nonexistence of nonrepeating positive orbits, exclusion
of additional cycles, nor universal Collatz convergence is proved.

The next arithmetic objective is a quantitative relation between the
reduced height, the real error, and the changing shifted cofactor for
actual source words. The separate finite objective remains exclusion of
the prescribed residual source's remaining carries.
