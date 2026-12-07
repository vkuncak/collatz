# Published source and dependency scope

## Evertse--Schlickewei--Schmidt

J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt, *Linear equations in
variables which lie in a multiplicative group*, Annals of Mathematics 155
(2002), 807--836. DOI: <https://doi.org/10.2307/3062133>.

- Publisher: <https://annals.math.princeton.edu/2002/155-3/p04>.
- Author manuscript: <https://arxiv.org/pdf/math/0409604>.
- Theorem 1.1, printed page 808: the number of nondegenerate solutions in a
  subgroup of `(K*)^n` of finite rank r is at most
  `exp((6n)^(3n)(r+1))`. Every coefficient is fixed and nonzero; no nonempty
  evaluated subsum may vanish. The definition and rank convention are on
  printed pages 807--808.

The primary theorem statement was opened and checked again during this
continuation. In our application n=3, r=2|S|+1. The integer shifted
numerators are variables; numerator/denominator factors of the fixed
rational centers stay in the coefficients. The complete subsum check
isolates the exact zero phase defect. Summation over the finite ordered
center pairs is then valid.

The external theorem supplies a **number** of exceptional transitions.
It supplies no largest-state bound in this application. The finite covered
prefix duration bound comes from a separate elementary source-height
argument; it must not be confused with a bound for the last exception
along an arbitrary orbit.

## Earlier repository dependencies

Baseline report/research integration: PR #17 commit
`26c321103b81bb3ec3edb2148248a322162c15f3`.

- `trajectory-bridges`: chronological completion, center defects, primitive
  periods, source-error persistence, and the actual `(1,2)^k` shadow family.
- `chronological-approximants`: the fixed-center unit-equation proof and
  its rank calculation. The finite-dictionary extension explicitly checks
  the extra phase degeneracies instead of importing the fixed-center result.
- `research_report/sections/rewriting_barriers.tex`: local dyadic countdown,
  resonant center switches, unbounded resets with fixed incoming information,
  and the valuation-vector collision. Those older statements are preserved;
  the present reset family is an explicit additional control.
- `residual-prefix-suffix`: original-target survival guards and exact
  normalized residual source used in the necessary residual escape condition.

The finite phase graph is explicit. No general rational 2-adic periodicity,
algebraicity of the chronological real limit, fixed-term compression from a
finite dictionary, or rate from qualitative unit-equation finiteness is
assumed. No literature-priority claim is made for the application.
