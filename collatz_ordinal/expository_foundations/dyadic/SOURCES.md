# Sources for the dyadic background

All mathematical claims in this component are supporting classical theory
or explicit calculations. No novelty is claimed. The report uses the
shortcut map `(3x+1)/2` on odd states; its symbol `C` is the symbol `T` in
Bernstein–Lagarias. The report's `Q` is their `Phi^{-1}`.

## 1. Published primary source: the parity conjugacy

Daniel J. Bernstein and Jeffrey C. Lagarias, **The 3x+1 Conjugacy Map**,
*Canadian Journal of Mathematics* **48** (1996), no. 6, 1154–1169.

- DOI: <https://doi.org/10.4153/CJM-1996-060-x>
- Publisher PDF, inspected directly:
  <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6975BB4A8C46CF6842217043AAF9EC13/S0008414X0004606Xa.pdf/3x_1_conjugacy_map.pdf>
- Author's copy:
  <https://websites.umich.edu/lagarias/doc/bernstein.pdf>
- Existing report bibliography key: `bernstein1996`.

Precise locations used:

| Location in the published paper | Role in the exposition |
|---|---|
| pp. 1154–1155, equations (1.1)–(1.4) | Map, binary shift, and normalized conjugacy |
| p. 1155, equation (1.5) | Parity code, denoted `Phi^{-1}` in the paper |
| p. 1155, equation (1.6) | Explicit inverse series; the paper indexes the ones starting at 1 |
| p. 1155, text after (1.6) | Rationality preservation by `Phi`, denominator-three reformulation, and separately stated Periodicity Conjecture |
| pp. 1166–1167, Appendix A, especially Corollary A.3 | Equivalence between the compatible residue bijection property and dyadic isometry |

The report supplies its own short finite-cylinder proof so that readers
can verify the precise parity and limiting conventions without leaving the
document. The paper's conjectural reverse rational inclusion is never used
as a theorem.

## 2. Primary author exposition: rational expansions

Keith Conrad, **The p-Adic Expansion of Rational Numbers**, author's
expository notes, University of Connecticut, undated, 8 pages.

- Author-hosted PDF, inspected directly:
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf>
- New bibliography key: `conradpadicexpansion`.
- The fragment `references.bib` in this directory supplies that key for the
  report maintainer; it does not replace the report's bibliography.

Precise location: Theorem 3.1 is stated on p. 3 and proved on pp. 4–5. It
characterizes rational numbers by eventual periodicity of their p-adic
expansions. The first page explicitly uses the lowest-order digit on the
left, also used in this report. The short proof here uses the bounded
integer-numerator recurrence for binary shifting.

This is an undated author note, not represented as a peer-reviewed article.
No publication year has been inferred from the website's crawl or update
date.

## 3. Published primary source: rational periodic states

Jeffrey C. Lagarias, **The set of rational cycles for the 3x+1 problem**,
*Acta Arithmetica* **56** (1990), no. 1, 33–53.

- DOI: <https://doi.org/10.4064/aa-56-1-33-53>
- Publisher metadata, inspected directly:
  <https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem>
- Mathematical Virtual Library archive of the published scan:
  <https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf>
- New bibliography key: `lagarias1990cycles`, also supplied in the fragment.

The archive PDF has 11 scanned two-page spreads. Its first spread includes
the preceding article's p. 32 on the left and Lagarias's p. 33 on the right.
Printed pp. 33–35 were rendered and read visually; the page numbers here are
the printed article pages, not PDF spread indices.

The report cites p. 34, equation (1.2): the rational periodic point for a word
of length `n` is its affine numerator divided by `2^n-3^s`. The surrounding
text describes the extension to odd-denominator rationals and the
correspondence with rational cycles. The report independently derives the
formula from the affine fixed-point equation. No empirical verification
bound or other numerical claim from this 1990 paper is used as current data.

## 4. Scope of the direct calculations

The reduced-denominator identity follows by taking the gcd in one rational
Collatz step. The example cycles, the finite-cylinder arithmetic, and the
small rational-score table are derived explicitly and checked in
`verify_dyadic.py`. No external numerical data or empirical Collatz cutoff
is needed for this supporting chapter.
