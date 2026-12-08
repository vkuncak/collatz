# External inputs and source audit

Date: 8 December 2026.

## Beukers--Schlickewei: the two-variable unit bound

F. Beukers and H. P. Schlickewei, *The equation x+y=1 in finitely
generated groups*, Acta Arithmetica **78** (1996), 189--199.
DOI: <https://doi.org/10.4064/aa-78-2-189-199>.

The [publisher entry](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/78/2/109078/the-equation-x-y-1-in-finitely-generated-groups)
was inspected for the publication details. The
[author manuscript](https://www.researchgate.net/profile/F-Beukers/publication/27708784_The_equation_xy1_in_finitely_generated_groups/links/53e731ea0cf25d674ea587e4/The-equation-x-y1-in-finitely-generated-groups.pdf)
was inspected directly: Theorem 1.1 on its first page gives the bound
`2^(8R+8)` for `X+Y=1` in the rational closure of a rank-`R` group.
The accessible manuscript carries a 2007 typesetting date; the journal
publication is from 1996. The original published scan is also indexed at
<https://matwbn.icm.edu.pl/ksiazki/aa/aa78/aa7826.pdf>.

This is a new explicitly attributed external input for the current
component. The application is proved locally: fixing a return word makes
its two coefficients fixed; adjoining their pair costs at most one rank
beyond the product of two `S`-unit groups. Thus the safe bound per word
and center pair is `2^(16|S|+16)`, not `2^(16|S|+8)`. The theorem is
not tested or formalized by the finite Python controls.

## Existing Evertse--Schlickewei--Schmidt input

J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt, *Linear equations in
variables which lie in a multiplicative group*, Annals of Mathematics
**155** (2002), 807--836; DOI <https://doi.org/10.2307/3062133>.

The [author paper](https://arxiv.org/pdf/math/0409604) was re-opened at
Theorem 1.1, p. 808. Its general bound specializes to
`exp(12^6(2|S|+1))` for the two-variable equation with fixed coefficients
and group rank `2|S|`. This gives a weaker alternative to the new
two-variable input. The preceding repository applications in
[FINITE_CENTER_ESCAPE.md](../phase-dictionary-units/FINITE_CENTER_ESCAPE.md)
and [SHIFTED_STATE_S_UNITS.md](../chronological-approximants/SHIFTED_STATE_S_UNITS.md)
remain unchanged.

## Inherited logarithmic-form separation

The order-rigidity theorem uses the Rhin estimate already recorded at
`approx:rhin` in
[arithmetic_approximation.tex](../../research_report/sections/arithmetic_approximation.tex),
with its existing attribution through Siefken, Proposition 31, and its
original-source access limitation. This round does not claim a new
proof, formalization, or fresh primary-source audit of that estimate.

All new orbit and coverage conclusions are deductions stated with their
own exact hypotheses. No literature-priority claim is made for them.
