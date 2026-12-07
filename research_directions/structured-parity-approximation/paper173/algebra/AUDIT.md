# Arithmetic audit of Paper 173/v1, Sections 5–7

## Finding and scope

I found no mathematical gap in the stabilized slope algebra, the first Subspace-Theorem application, the restriction-stable coordinate basis, or the persistent greatest monomial. I reconstructed these steps independently in paper173_algebra.tex. Their validity is conditional on the finite coordinate list and real-size estimates supplied by the preceding graph and orbit arguments. The final application at the prime 2 also needs its own form-independence and denominator checks; that component is being audited separately.

This is an audit of specified mathematical arguments, not an inference from rStation's reviewer status. I read the full versioned Markdown and compared the two invoked Diophantine theorems with the sources listed in SOURCES.md. I did not re-prove those deep theorems. Neither theorem is being replaced by a finite numerical experiment.

The report-ready reconstruction uses the paper's notation \(M_j,Y_i,\alpha_i,\rho,D,d_{ib},Z_b,J_{Nb}\), states the interface assumptions, and separates the lemmas. Existing repository files have not been edited.

## 1. The infinite field is not the field in the theorem applications

The field \(F\) constructed from infinitely many slope sequences need not be a number field, and the group of all its slope classes need not have finite rank. Applying the cited Diophantine theorems directly to that field and entire group would need additional hypotheses.

The argument does not do this. For the unit-equation step, it fixes one finite supported polynomial. After choosing a minimal vanishing subsum, its ratio variables at each scale are rational \(\{2,3\}\)-units. With \(d\) variables, the coordinate product group has rank \(2d\), fixed throughout that application. The ambient field can be \(\overline{\mathbb Q}\).

For the first Subspace-Theorem step, the point is a finite rational vector of monomial evaluations. The place set is \(\{\infty,2,3\}\), and all form coefficients are fixed rational numbers. The second application likewise expands one fixed finite set of Laurent polynomials after fixing the group cutoff.

Thus \(F\) keeps coefficient identities consistent across scales. It is not the arithmetic field to which the deep theorems are applied.

## 2. Stabilization rules out hidden identities on later subsequences

The diagonal extraction tests every equality between a finite multiplicative expression in the slopes and a constant positive \(\{2,3\}\)-unit. There are countably many tests. Each is eventually true or eventually false on the chosen subsequence, and this remains so on every further infinite restriction.

Suppose a fixed rational linear combination of distinct classes vanished infinitely often. Choose a fixed minimal vanishing subsum on an infinite restriction and divide by one term. Minimality gives a nondegenerate unit equation with fixed coefficients. Its finite set of possible ratio tuples forces one ratio to equal a fixed unit at infinitely many retained scales. Stabilization forces that equality eventually, contrary to the classes being distinct.

This proves more than absence of an identity on the current sequence: a nonzero polynomial cannot acquire an identity on any later infinite restriction. The property passes to the fraction field because its denominators are eventually nonzero.

The quotient by constant units is torsion-free because the sequences are positive. If a sequence has a fixed positive power eventually constant, it is eventually the unique positive root of that constant. Each finitely generated subgroup of the quotient is free abelian. Actual lifts of a basis give a Laurent polynomial algebra. No claim that the entire quotient is finitely generated or free is needed.

Two control examples explain why these precautions matter:

- Without stabilization, two unit sequences whose ratio alternates between \(1\) and \(2\) represent different eventual classes, yet their difference vanishes infinitely often.
- Without grouping modulo constants, \(2^k\) and \(2^{k+1}\) would appear to be distinct supported monomials although \(2^{k+1}-2\cdot2^k\) vanishes identically.

The paper performs both operations.

## 3. The first Subspace-Theorem argument has fixed forms

For \(Q=\sum_hc_hh\), the triangle inequality gives the upper real rate \(\rho(Q)\le\max_h\rho(h)\). If a positive exponential loss occurred infinitely often, retain one maximizing coordinate \(h_0\) and use the vector of the finitely many supported representatives.

The forms are coordinate projections except that, at the real place, the \(h_0\)-projection is replaced by \(\sum_hc_hX_h\). Its \(h_0\)-coefficient is nonzero, so the forms remain independent. The original product of norms over the three places is exactly one because the coordinates are units. The replacement multiplies it by \(|Q/h_0|_\infty\), which is exponentially small. The projective height is at most \(2^{Bk}\) for a fixed \(B\), so the theorem applies with a fixed positive exponent.

One proper rational subspace then contains infinitely many vectors and yields a fixed nonzero rational relation between the supported representatives. The preceding nonvanishing argument rules it out. This proves

\[
\rho(Q)=\max_{h\in\operatorname{supp}Q}\rho(h)
\]

even when several monomials have equal real rate. Equal rates are precisely where a triangle-inequality argument alone is insufficient.

The unit hypothesis is substantive. General integer sequences \(2^k\) and \(2^k-1\) have equal real rate while their difference is \(1\). Their fixed-place norm product is not the unit product used above. That example does not contradict the paper.

## 4. The basis is selected in a vector space of sequences

At one particular scale all evaluated coordinates are rational scalars. Their scalar rank at that scale is irrelevant. The columns used in determinants are the coordinates of the sequences in their finite-dimensional span over \(F\).

The smallest spanning sublist is chosen over all infinite restrictions. Any later \(F\)-relation would permit elimination of one basis coordinate, using eventual nonvanishing of its coefficient. Substituting into the spanning expressions would contradict the chosen minimum. This is exactly the robustness needed when the Subspace Theorem supplies an unspecified infinite set of scales.

Ordinary eventual independence would not suffice. The sequences \(1\) and \((-1)^k\) are independent over the constant field under eventual equality, but become dependent on the even indices. This is a control example, not a counterexample to the paper: its minimum-over-restrictions choice prevents that problem.

## 5. Weighted determinant maximization has the correct sign

Choose an original-coordinate basis maximizing

\[
\rho(\det I)-\sum_{i\in I}\alpha_i.
\]

If \(Y_i=\sum_b c_{ib}Z_b\) and \(c_{ib}\ne0\), replacing column \(b\) by \(Y_i\) multiplies the determinant by \(c_{ib}\). Comparing the two scores gives

\[
\rho(c_{ib})+\alpha_{i_b}\le\alpha_i.
\]

After multiplication by one common polynomial denominator \(D\), the no-cancellation lemma bounds every monomial of \(d_{ib}=Dc_{ib}\):

\[
\rho(h)+\alpha_{i_b}\le\rho(D)+\alpha_i.
\]

Both signs have the required direction. Denominator clearing alone would not give this monomialwise inequality.

The original coordinate \(Y_0\) has rate \(\Delta+\theta\), while the other weighted coordinate terms have rates at most \(\Delta+(1-\eta)\theta\). One coefficient column of \(DY_0\) must achieve its full rate. In that column every later contribution is separated from a greatest initial monomial by at least \(\eta\theta>0\). It cannot cancel that monomial. The same initial monomial works for every finite cutoff \(N\).

A translation-invariant order on the torsion-free group, refining real rate, is enough to select the greatest monomial and later triangularize shifted forms. A well-order on the group is unnecessary; every support in use is finite.

## 6. Dependency and quantifier ledger

| Object | Must be fixed before | Reason checked |
|---|---|---|
| \(S=\{\infty,2,3\}\) | Every arithmetic application | The common denominator clears moving denominator primes outside \(S\). |
| Finite coordinate list and \(C_0\) | Group cutoff \(N\) | The list includes every pair type, not just those used before one cutoff. |
| Unit tests, \(\Gamma,\mathcal R,F\) | Coordinate-basis choice | Stabilization preserves identities on later restrictions. |
| Persistent and weighted basis | Coefficients \(d_{ib}\) | Minimum rank prevents later dependencies; the determinant score bounds supported rates. |
| \(D,d_{ib},b_*,m_*\) | Cutoff \(N\) | Finitely many coordinate expressions use finitely many slopes. |
| The valuation cost \(C_1\) | Cutoff \(N\) | Fixed heights give \(C_1=C_D+C_0+C_*\). |
| Laurent generators, exponent box, forms, dimension | Limit \(k\to\infty\) | Dependence on already selected \(N\) is allowed; dependence on the scale is not. |
| Subspace exponent | Each application | A fixed positive saving is compared with a fixed height bound. |

The expressions for \(D\) and \(m_*\) can contain large slope indices. This is harmless: they contain only finitely many indices and are fixed before selecting \(N\). The cutoff is selected using the unbounded sequence \(w_N=\lim_kv_2(M_N)/k\). No uniform height bound over all field elements is asserted.

Constants in \(t_j=O_j(k)\) may grow with \(j\). For any fixed finite cutoff, all needed times and estimates hold simultaneously at sufficiently large scales.

The positive lower spacing constant for long arcs may depend on the retained contradiction sequence. That does not invalidate qualitative existence of \(K,X_0\). Negating the finite theorem supplies a sequence with both \(K_i\to\infty\) and \(|x_i|\to\infty\); excluding such a sequence after its permitted extractions is sufficient. No uniform lower spacing constant over all hypothetical sources is needed.

## 7. Consequences and remaining limits

The reconstructed lemmas replace an opaque citation to the arithmetic core with explicit checked arguments. No repair was needed under the interface hypotheses.

They remain qualitative. The ESS count does not locate the final scale where a solution occurs. None of the field, basis, or Subspace-Theorem steps produces a numerical \(K\), \(X_0\), or a \(4L_r\) bound for the actual tail.

If the complete finite theorem passes the remaining interface audit, it can target descent below the original \(N_r=2^{L_r}-1\) from

\[
H_r=(3^{L_r+2}+c_r)/64,\qquad c_r\in\{13,29\}.
\]

For \(L_r\ge7\),

\[
H_r<3^{L_r+2}/32<9\cdot4^{L_r}/32<(2^{L_r}-1)^2.
\]

Thus its application with \(b=0,\eta=1/2\) drops below \(\sqrt{H_r}<N_r\). The language hypothesis still has to be established on the actual \(K\lfloor\log_2H_r\rfloor\)-bit tail, at factor length \(\lfloor\log_2H_r\rfloor\). This is conditional, not a demonstrated complexity bound for the residual family.

## Validation record

The full versioned source was read and its Markdown hash matches the parent audit's independently retrieved snapshot. ESS Theorem 1.1 and Bilu Theorems 2.3/2.3′ were checked against their uses. The report-ready reconstruction received independent read-only review from the parent and the reviewer of the second Subspace-Theorem application; neither requested a mathematical correction.

No finite numerical test is presented as verification of the asymptotic steps. Source-cache files are inspection material and should not be copied into a Git deliverable.

The parent's separate BIASED_WORDS.md interface lemma was also reviewed: the de Bruijn linearization supplies exactly \((K-1)m+1\) distinct aligned windows, the injective length-three code preserves them and gives at least \(2/3\) ones, and the source-height caveat is correct. No correction was requested.
