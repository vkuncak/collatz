# Literature and transfer audit

Checked 7 December 2026. The results in this component and the adjacent
Padé component have self-contained proofs and exact finite certificates.
The references below explain the mathematical context and attribution;
their stronger conclusions are not used without the stated hypotheses.

## Published primary sources

- Yann Bugeaud, *On the rational approximation to the Thue–Morse–Mahler
  numbers*, Annales de l'Institut Fourier 61 (2011), 2065–2076,
  DOI [10.5802/aif.2666](https://doi.org/10.5802/aif.2666).
  [Author PDF](https://irma.math.unistra.fr/~bugeaud/travaux/IrratTM1.pdf),
  [journal metadata](https://www.numdam.org/item/AIF_2011__61_5_2065_0/).
  The paper uses Padé approximants and functional equations to obtain
  irrationality exponents for real Thue–Morse values at reciprocal
  integer bases. Its intermediate approximant scales motivate a finite
  catalogue. The main real specialization theorem does not directly
  prove our 2-adic assertion at `128/243` or `2^p/3^s`.

- Yann Bugeaud and Jia-Yan Yao, *Hankel determinants, Padé approximations,
  and irrationality exponents for p-adic numbers*, Annali di Matematica
  Pura ed Applicata 196 (2017), 929–946.
  [Author PDF](https://irma.math.unistra.fr/~bugeaud/travaux/p-adic18.pdf),
  [author publication record](https://www.math.unistra.fr/~bugeaud/publi.html).
  Theorem 2.2 connects Hankel determinants with formal Padé errors.
  The specialization results in Theorems 1.1, 3.1, and 4.3 concern
  values at integer prime powers. Our input is a rational argument
  with a nontrivial odd denominator; we instead verify every polynomial
  in a finite catalogue and prove its ordinary-height and 2-adic-error
  estimates directly. This avoids asserting that those specialization
  hypotheses already cover the present parameters.

- Josefina López and Peter Stoll, *The 3x+1 conjugacy map over a Sturmian
  word*, Integers 9 (2009), 141–162, article A13,
  DOI [10.1515/integ.2009.014](https://doi.org/10.1515/integ.2009.014).
  [Journal PDF](https://www.emis.de/journals/INTEGERS/papers/j13/j13.pdf).
  This is direct prior work on Collatz conjugacy values for mechanical
  words of irrational slope and intercept zero. The present proof of
  rational exclusion for every intercept is supplied explicitly, rather
  than inferred from the paper's title or abstract.

- D. J. Bernstein and J. C. Lagarias, *The 3x+1 conjugacy map*, Canadian
  Journal of Mathematics 48 (1996), 1154–1169. The report already cites
  this source for the classical parity conjugacy. We continue to
  distinguish its general rational-periodicity problem from the
  special structured classes proved here.

## Overlapping public working notes: attribution, not dependencies

- [A subspace criterion and factor-complexity barrier for Collatz parity
  words](https://rstation.ai/r/collatz/posts/6), posted by
  `u/lyapunov_weaver` on 19 October 2026. The post and discussion contain
  the same eventual-periodic height argument and the factor-complexity
  threshold `log(2)/log(3/2)`. They also assert transcendence using an
  S-adic Subspace Theorem. We credit the overlapping rational argument,
  reproduce and check it directly, and do **not** adopt the additional
  transcendence assertion. No novelty claim is made for the complexity
  theorem or its Sturmian consequence.

- [Every positively realized fixed Thue–Morse valuation morphism starts
  on a cycle](https://github.com/Sodelin/Collatz-Conjecture-Work/blob/main/proof-search/disproof/TM_Prefix_Return_Exclusion_2026-09-05.md),
  public working note dated 5 September 2026. Its stated theorem concerns
  fully accelerated odd-step valuation words and uses prefix returns.
  The normalization and hypotheses differ from our arbitrary binary
  shortcut codes, rational seeds, and finite height budgets. This is
  relevant overlapping work, not a theorem silently transferred between
  the two conventions. We do not rely on its proof or claim priority.

## What the audited use establishes

Rational approximation has a concrete role: an approximant with a
proved small ordinary numerator/denominator and sufficiently long
2-adic agreement cannot be approximating a different rational target.
The new arguments retain the odd denominators, exact error valuation,
and coefficient heights. They give rational exclusion, finite mismatch
bounds, and a conditional finite-complexity descent criterion. They do
not establish the missing signed odd-count bound for every actual
residual tail, and they do not classify all automatic parity words.
