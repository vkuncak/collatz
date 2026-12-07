# Padé approximants at one third: what is certified and what is missing

Status: ordinary mathematical research note, 7 December 2026. The explicit counterexample and bounds are elementary. This is not an assertion that every Padé strategy fails.

## 1. The generating series and its two evaluations

For a positive valuation code put

\[
 b_j=2^{S_j},\qquad F(z)=\sum_{j\ge0}b_jz^j.
\]

Then `F(1/3)=3 alpha` in the real completion and `F(1/3)=-3 y0` in the dyadic completion when the hypotheses of the chronological two-completion theorem hold. In particular `z=1/3` is a 2-adic **unit**. High formal order at `z=0` is not a factor `2^{-N}` after specialization. Divisibility has to come from the coefficients `b_j` and from the actual Padé denominator.

Real convergence gives a fixed `K>=1` such that `b_j<=K 3^j`. It gives no general rate of convergence at this boundary point.

## 2. A completely explicit failure of the naive precision transfer

Take the valid positive valuation code

\[
 (a_1,a_2,\ldots)=(1,1,2,3,1,1,1,1,\ldots).
\]

This is a formal code, not a claimed positive integer orbit. Its first coefficients are

\[
 (b_0,\ldots,b_6)=(1,2,4,16,128,256,512),
\]

and from `j=6` onward the coefficients double. Define

\[
 P(z)=2+3z+18z^2-92z^3,\qquad
 Q(z)=2-z+12z^2-144z^3.
\]

Direct coefficient multiplication gives

\[
 Q(z)F(z)-P(z)=-13824z^7+O(z^8),
\]

so this is a genuine type `[3/3]` Padé pair, with error order seven. Yet

\[
 F(1/3)=67/9,\quad Q(1/3)=-7/3,\quad P(1/3)=43/27,
\]

\[
 \frac{P(1/3)}{Q(1/3)}=-\frac{43}{63},\qquad
 F(1/3)-\frac{P(1/3)}{Q(1/3)}=\frac{512}{63}.
\]

The dyadic error therefore has exact valuation **nine**. The raw degree-six truncation has error `1024/729`, of exact valuation **ten**. The Padé replacement is worse here, despite annihilating the formal coefficients through degree six. Its ordinary error is also larger.

Moreover, the primitive integer denominator has `Q(0)=2`. Normalizing the constant coefficient to one produces `-1/2` as the coefficient of `z`; 2-adic integrality of the normalized coefficient list cannot be assumed. The evaluated denominator's valuation must be included as well.

The dyadic loss does not depend on using the eventual-one continuation. For **every** continuation of the first six valuations, the first residual coefficient is

\[
 r_7=2b_7-b_6+12b_5-144b_4.
\]

Here `-b_6=-512` is the unique term of valuation nine; the others have valuations at least ten. Every later residual coefficient has valuation at least ten by (3.2). Since `Q(1/3)=-7/3` is a two-adic unit, the specialized Padé error always has exact valuation nine. The raw degree-six tail has exact valuation `S_7>=10`.

An actual positive integer example is `y0=263`, whose odd states begin `263,395,593,445,167,251,377,283`, with valuations `(1,1,2,3,1,1,2)`. Its dyadic series value is `-3y0=-789`; hence the Padé error is `-49664/63`, of valuation nine, whereas the raw degree-six error is `-579584/729`, of valuation eleven. This last example is strictly a dyadic check on an actual positive orbit. That orbit eventually reaches the known cycle, so its infinite real chronological series diverges; no claim of finite real convergence is made for `263`.

This example refutes only these two shortcuts:

* formal error order at zero automatically gives the same order in the sequence `S_j` at `z=1/3`;
* normalized Padé denominators for these coefficients automatically lie in `Z_2[z]`.

## 3. Exact specialization formulas

Let `L,M>=0`, `N=L+M`, and let integer polynomials

\[
 Q(z)=\sum_{j=0}^M q_jz^j,\qquad\deg P\le L
\]

satisfy `QF-P=O(z^{N+1})`. Assume explicitly that `Q(1/3)!=0`. For `k>N` write

\[
 r_k=\sum_{j=0}^M q_j2^{S_{k-j}}.
\]

The exact specialization is

\[
 F(1/3)-\frac{P(1/3)}{Q(1/3)}
 =\frac1{Q(1/3)}\sum_{k>N}\frac{r_k}{3^k}.
 \tag{3.1}
\]

It converges in both relevant completions when the original series does. A valid dyadic lower bound is

\[
 v_2\!\left(F(1/3)-\frac{P(1/3)}{Q(1/3)}\right)
 \ge
 \min_{0\le j\le M}\{v_2(q_j)+S_{N+1-j}\}
 -v_2(Q(1/3)),
 \tag{3.2}
\]

with `v2(0)=infinity`. Each later coefficient has a lower bound at least one larger for each increase of `k`, because `S_{r+1}>=S_r+1`. To replace (3.2) by an exact valuation, one still needs to rule out cancellation at the first potentially minimal coefficient and at any subsequent equal-valuation terms after an unexpectedly large first cancellation.

For real error, put

\[
 \mathcal E(t)=\sum_{r>t}b_r3^{-r}.
\]

Reindexing the absolutely convergent series gives

\[
 \left|F(1/3)-\frac{P(1/3)}{Q(1/3)}\right|
 \le\frac{1}{|Q(1/3)|}
 \sum_{j=0}^M |q_j|3^{-j}\mathcal E(N-j).
 \tag{3.3}
\]

In particular the immediate upper bound uses `mathcal E(L)`, multiplied by an evaluated denominator and coefficient cost. Formal order `N+1` does not itself improve the real tail rate at the boundary.

## 4. An honest generic determinant height estimate

The Padé equations on the coefficients of degrees `L+1,...,L+M` are `M` homogeneous integer equations in the `M+1` coefficients of `Q`. Put

\[
 B=K3^{L+M}.
\]

Every matrix entry has magnitude at most `B`. Taking maximal-rank minors gives a nonzero integral kernel vector with

\[
 |q_j|\le M!B^M=:C.
 \tag{4.1}
\]

If the rank is smaller than `M`, use a full-rank row and column minor; the same upper bound remains valid. This construction need not produce `Q(0)!=0` or `Q(1/3)!=0`; those are separate checks.

The coefficients of `P` have magnitude at most `(M+1)CB`. For the pair selected by this bounded-minor construction, homogenizing numerator and denominator at `1/3`, and then reducing, gives the safe height bound

\[
 H\!\left(\frac{P(1/3)}{Q(1/3)}\right)
 \le (L+1)(M+1)M!\,B^{M+1}3^{\max(L,M)}.
 \tag{4.2}
\]

For balanced degree `L=M=m`, this is `log H=O(m^2+m log m)`. It is an **upper bound**, not a lower bound: actual coefficient or evaluation gcds can improve it dramatically. Such improvement must be proved for the selected approximants. The presently automatic lower precision bound (3.2), without extra coefficient divisibility, only starts at `S_{L+1}` before the evaluated-denominator cost. Since real convergence also gives `S_j<=j log_2(3)+O(1)`, raw index-based precision is linear in the cutoff. The unrefined determinant bound consequently does not certify a useful height-versus-precision exponent.

More precisely, after making the integer coefficient vector of `Q` primitive, some `q_j` is odd and `Q(1/3)` is two-integral. Thus the right-hand side of (3.2) is at most `S_{N+1}`. To certify superlinear dyadic precision by this route one must prove additional cancellation in the residual itself, beyond the displayed termwise valuation bound.

## 5. Degree-one denominators are periodic completion

For a type `[L/1]` approximant with nondegenerate matching equation, one may take

\[
 Q(z)=1-2^{a_{L+1}}z.
\]

It replaces the coefficient tail after `b_L` by a geometric progression with ratio `2^{a_{L+1}}`. At `1/3` it is exactly completion by a constant valuation tail, a special case of the periodic-center approximants in `ARITHMETIC_APPROXIMATION_EXTENSIONS.md`. Its extra dyadic precision is therefore actual agreement with that periodic code, and its denominator/height has to be charged as in that note. This family supplies no automatic independent cancellation mechanism.

With the factor three in `F(1/3)=3 alpha` included, the exact identity is `P(1/3)/(3 Q(1/3)) = Q_L + m_L/(3-2^{a_{L+1}})`.

## 6. A concrete certificate target for further work

For a selected unbounded sequence of Padé pairs, the necessary missing certificate should explicitly provide:

1. nonvanishing of `Q(1/3)`;
2. an upper bound for the **reduced specialized** rational height;
3. an exact dyadic error or a sufficient lower bound after subtracting `v2(Q(1/3))`;
4. a real error estimate at `1/3`, with the actual coefficient norm and evaluated denominator included;
5. a fixed-place/fixed-form theorem whose product really gains a positive power of that height, with algebraicity stated as a separate hypothesis when required.

The structured Thue–Morse approximants in the repository's `rational_tails.tex` succeed precisely because they have explicit polynomial identities, specialized odd denominators, exact leading valuations, and substantial cancellation. No corresponding structure has yet been proved for an arbitrary actual chronological code. The paper173 fixed-coordinate argument likewise cannot be applied by enlarging a coefficient list after the cutoff is chosen.
