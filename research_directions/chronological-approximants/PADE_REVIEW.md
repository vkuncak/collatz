# Independent proof review of the Padé specialization component

Date: 2026-12-07. Reviewer: `carry_precision`.

**Result: PASS.** No mathematical correction is required. The parent will make the accepted clarification that the displayed generic height bound applies “for the pair selected by this construction.” This review leaves both source notes unchanged.

## Scope

Read and independently checked:

- `carry-series-drafts/series/PADE_AUDIT.md`;
- `carry-series-drafts/series/pade_specialization.tex`.

The review covers the general specialization identity, the dyadic and real error bounds, the primitive-denominator precision ceiling, the determinant height estimate, the explicit formal counterexample, its all-continuations extension, the actual source 263 control, and the degree-one periodic completion identity. It does not assert that every higher-order Padé strategy fails.

## General specialization and precision

Put \(b_j=2^{S_j}\), \(F(z)=\sum b_jz^j\), \(N=L+M\), and assume the displayed integer pair satisfies \(QF-P=O(z^{N+1})\) and \(Q(1/3)\ne0\). Finite convolution gives exactly

\[
 F(1/3)-\frac{P(1/3)}{Q(1/3)}
 =Q(1/3)^{-1}\sum_{k>N}r_k3^{-k},\qquad
 r_k=\sum_{j=0}^M q_j2^{S_{k-j}}.
\]

No problematic negative indices occur in the tail: \(k>N\ge M\). Finite multiplication preserves convergence in each completion in which the original series converges. In the real completion the positive original series is absolutely convergent, so the stated reindexing is valid.

The nonarchimedean triangle inequality gives

\[
 v_2(r_k)\ge\min_j\{v_2(q_j)+S_{k-j}\}.
\]

For \(k=N+1+t\), each finite term on the right is at least its value at \(N+1\) plus \(t\), because every valuation letter is positive. This proves convergence and the displayed tail lower bound. Subtracting \(v_2(Q(1/3))\) is necessary and is correctly included. Exact precision requires the separate noncancellation check stated in the notes.

For primitive integer \(Q\), at least one coefficient is odd and \(Q(1/3)\in\mathbb Z_2\). Thus the right-hand side of the displayed termwise lower bound is at most \(S_{N+1}\). This limits what that particular bound certifies; it does not upper-bound the actual precision after cancellation. Under real convergence, boundedness of \(b_j3^{-j}\) gives \(S_j\le j\log_2 3+O(1)\), as used.

For the real error, substituting \(r=k-j\) gives exactly the factor \(3^{-j}\mathcal E(N-j)\). Since \(N-j\ge L\), the coarser estimate by \(\mathcal E(L)\) is valid. Neither a real tail rate nor a new dyadic factor is supplied merely by formal order at zero.

## Generic height bound

The matching matrix has \(M\) rows, \(M+1\) columns and entries bounded by \(B=K3^{L+M}\ge1\). If its rank is \(r\le M\), choose an invertible \(r\)-column minor and one additional column. The signed maximal minors give a nonzero integral relation supported on these columns; dependence of the remaining rows makes it a kernel vector for the entire matrix. The coefficient bound is

\[
 r!B^r\le M!B^M=:C.
\]

The rank-zero case uses a coordinate vector and obeys the same bound, including \(M=0\). Low-degree convolution then gives \(|p_j|\le(M+1)CB\). With \(D=\max(L,M)\), both \(3^DP(1/3)\) and \(3^DQ(1/3)\) are integers. Bounding their sums termwise, and then reducing the fraction, gives the stated safe bound

\[
 H\!\left(\frac{P(1/3)}{Q(1/3)}\right)
 \le (L+1)(M+1)M!B^{M+1}3^D.
\]

This is the height bound for the bounded pair supplied by the minor construction, conditional on its evaluated denominator being nonzero. The construction itself need not ensure either \(Q(0)\ne0\) or \(Q(1/3)\ne0\); the notes correctly retain both checks. For fixed \(K\), balanced degrees give the asserted \(O(m^2+m\log m)\) logarithmic upper bound. Nothing here supplies a lower bound for height or precludes useful gcd cancellation.

## Explicit precision controls

The stated coefficient list and polynomial multiplication give order seven with \(r_7=-13824\) for the eventual-one formal code. Direct rational evaluation gives

\[
 F(1/3)=67/9,\quad P(1/3)=43/27,\quad Q(1/3)=-7/3,
\]

and the two errors \(512/63\) and \(1024/729\), with exact dyadic valuations nine and ten. Normalizing \(Q(0)=2\) introduces the nonintegral coefficient \(-1/2\), as claimed.

For every positive-letter continuation of the first six valuations, the term \(-b_6=-512\) in \(r_7=2b_7-b_6+12b_5-144b_4\) uniquely has valuation nine. All other terms have valuation at least ten. Every later residual coefficient has valuation at least ten, by the preceding monotone termwise bound. Since \(Q(1/3)\) is a two-adic unit, the complete specialized error has exact valuation nine. The raw tail has a unique leading valuation \(S_7\ge10\).

An independent exact-integer replay of source 263 reproduced the states

\[
 263,395,593,445,167,251,377,283
\]

and the seven valuations \((1,1,2,3,1,1,2)\). Exact rational arithmetic gives the Padé error \(-49664/63\), of valuation nine, and the raw degree-six error \(-579584/729\), of valuation eleven. The orbit reaches one after 27 odd steps. Consequently the actual-source example is a valid dyadic control but has no finite real chronological-series value; the notes explicitly avoid such a claim.

## Degree-one identity and conclusion

The matching equation gives \(Q(z)=1-2^{a_{L+1}}z\). Its rational completion has a geometric coefficient tail beginning after \(b_L\). Dividing by three to pass from \(F(1/3)\) to the orbit-series normalization yields exactly

\[
 \frac{P(1/3)}{3Q(1/3)}
 =Q_L+\frac{m_L}{3-2^{a_{L+1}}}.
\]

The factor three is correct. This agrees with constant-letter periodic completion and does not independently create residual cancellation. The concluding certificate requirements accurately retain nonvanishing, reduced height, denominator-adjusted dyadic error, real error, and the hypotheses of the intended fixed-place theorem.
