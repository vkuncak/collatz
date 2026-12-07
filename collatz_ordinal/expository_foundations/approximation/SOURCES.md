# Sources inspected for the approximation foundations

No verbatim source passages are reproduced. The elementary proofs and
the inverse-polynomial example are written out in the new report chapter.
This list distinguishes inspected texts from theorems invoked through
an explicit primary research application.

## Height and the elementary-versus-logarithmic distinction

Michel Waldschmidt, *Linear Independence of Logarithms of Algebraic
Numbers*, IMSc Report 116 (1992), author-hosted electronic text dated
29 August 2016:

<https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf>

Author's bibliographic page:
<https://webusers.imj-prg.fr/~michel.waldschmidt/texts.html>

Inspected locations:

- Introduction, printed page ii and Chapter 1, printed page 1-4:
  elementary denominator bounds versus effective estimates in the
  exponent size.
- Chapter 3, Lemma 3.9, printed page 3-6 (PDF page 24): absolute
  logarithmic height equals the logarithm of Mahler measure divided
  by algebraic degree.
- Chapter 3, printed page 3-9: the nonzero-integer starting point of
  Liouville-type estimates. The report proves its required rational
  specialization directly.

New bibliography key: `waldschmidt1992`.

## Continued fractions

A. J. van der Poorten, *An Introduction to Continued Fractions*.
Inspected public author-text exposition, Sections 1--3, PDF pages 1--3:

<https://homepages.math.uic.edu/~kauffman/VanPoortenIntroCF.pdf>

This contains the recurrences, determinant identity, tail formula,
alternation and error bound used as background. The public file has
23 PDF pages. It is not assumed to share the pagination of the
published chapter with the same title.

Publisher metadata for the chapter in *Diophantine Analysis*, edited by
J. H. Loxton and A. J. van der Poorten, Cambridge University Press (1986),
pp.99--138:

<https://doi.org/10.1017/CBO9780511721304.007>

<https://www.cambridge.org/core/books/abs/diophantine-analysis/an-introduction-to-continued-fractions/C40F0E21FF53C5BB0CF1788C3FF988F2>

New bibliography key: `poorten1986`. The report supplies its own short
proofs of the precise identities it uses; it does not import a cycle
conclusion from continued-fraction quality alone.

## Hensel lifting

Keith Conrad, *Hensel's Lemma*, author-hosted original exposition:

<https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf>

Inspected Theorem 2.1 and its digit-lifting proof, PDF pages 1--3.
The report proves the simple-root statement and the exact valuation
identity from the polynomial difference quotient. Its explicit example
is `6X^4-X+1`, selected from the existing inverse equations rather than
copied from the source's square-root example.

New bibliography key: `conradhensel`.

## Rhin's explicit real bound

Jason Siefken, *A Minimal Subsystem of the Kari--Culik Tilings*, author
manuscript dated 28 September 2015, Proposition 31, PDF page 27:

<https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf>

The proposition explicitly attributes the following universal statement
to Rhin: for integer `u_0,u_1,u_2` and
`H=max(|u_1|,|u_2|)>=2`, the absolute value of
`u_0+u_1 log2+u_2 log3` is at least `H^(-13.3)`.
The separate asymptotic exponent `7.616` is not used in the report.

Original publication: Georges Rhin, *Approximants de Padé et mesures
effectives d'irrationalité*, in *Séminaire de Théorie des Nombres,
Paris 1985--86*, Progress in Mathematics 71 (1987), pp.155--164:

<https://doi.org/10.1007/978-1-4757-4267-1_11>

The original chapter's full proof remains uninspected. The new exposition
retains that limitation and the exact universal form used in the
existing report. Existing keys: `rhin1987`, `siefken2015`.

## Yu's exact algebraic product bound

Kunrui Yu, *Linear Forms in p-adic Logarithms III*, Compositio
Mathematica 91(3) (1994), pp.241--276:

<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>

Inspected printed pages 241--242 as rendered images, corresponding to
PDF pages 2--3. Those pages give the global field degree, prime-ideal
valuation, nonzero algebraic bases, nonzero product-minus-one condition,
ordered height and principal-complex-logarithm bounds, exact coefficient
`22000`, and the auxiliary-height refinement when the last exponent
has minimal prime-adic valuation.

No multiplicative independence of the bases is required by this
introductory theorem. Local units hold in the report's applications,
but are not inserted as a restriction of the original general statement.
At the embeddings used here, the local ramification and residue degrees
are one; the global field degree still enters the constant. Existing
key: `yu1994`.

## Scope of attribution

These are background references and exact external dependencies, not
claims that the report originated the underlying methods. The new
finite checker does not test Rhin's or Yu's theorem. Formal-series
Padé approximation and symbolic-word background are provided by a
separate component.
