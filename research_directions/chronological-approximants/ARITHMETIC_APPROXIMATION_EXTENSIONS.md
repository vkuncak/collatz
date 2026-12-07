# Fixed forms and periodic-tail approximants for the chronological series

Status: ordinary mathematical research note, 7 December 2026. The elementary statements below are proved here; the algebraic-target consequence invokes the classical Subspace Theorem. None excludes a divergent Collatz orbit. No priority claim is made.

## 1. Setup and dependencies

Assume a nonrepeating positive odd Syracuse orbit `y_n`, with actual valuations `a_i >= 1`, partial sums `S_n`, and

\[
 Q_n=A_n/3^n,\qquad m_n=2^{S_n}/3^n,
 \qquad m_n y_n=y_0+Q_n.
\]

The repository's `FORWARD_TWO_COMPLETIONS.md` proves

\[
 Q_n\longrightarrow\alpha>0\quad\text{in }\mathbb R,
 \qquad |Q_n+y_0|_2=2^{-S_n},\qquad m_n\longrightarrow0.
\]

Write

\[
 E_n=\alpha-Q_n,\qquad T_n=E_n/m_n.
\]

Because every future valuation is at least one,

\[
 T_n=\sum_{j\ge0}\frac{2^{S_{n+j}-S_n}}{3^{j+1}}
 \ge\sum_{j\ge0}\frac{2^j}{3^{j+1}}=1.
\]

Equality would force all later valuations to equal one. That cannot happen to a positive odd integer: an all-one run replaces `y+1` by `3(y+1)/2` and exhausts its finite 2-adic valuation. Thus `T_n>1` and `alpha>1`.

**Attribution.** The normalized real defect, its strict lower bound, the all-one subtraction, and its plateau interpretation already occur in rStation paper 168/v1, Sections 3–4 and 7, <https://rstation.ai/problems/collatz/papers/168>. They are background here. The repository's `rational_tails.tex` already uses eventually periodic rational seeds and exact agreement versus height. The contribution of the following calculations is an explicit normalization of the products and the resulting audit of what an approximation argument would still need.

## 2. All fixed two-variable systems at the three natural places fail on the raw sums

**Proposition 1.** At each place `v in {infinity,2,3}`, fix two linearly independent linear forms in two variables, with coefficients in a valued extension of the corresponding completion. Normalize each absolute value to restrict to the ordinary absolute value on rational numbers. Then, for a constant `C>0` depending on these six forms and on the orbit, and all sufficiently large `n`,

\[
 \prod_{v\in\{\infty,2,3\}}\prod_{j=1}^2
 |L_{v,j}(A_n,3^n)|_v
 \ge C\,3^n E_n2^{-S_n}>C.
 \tag{2.1}
\]

This is an elementary assertion about fixed forms. Algebraicity of their coefficients is needed only if one subsequently invokes a Diophantine theorem.

**Proof.** Put `q=3^n`. At infinity, write a form as `uA+vq=q(uQ_n+v)`. If `u alpha+v != 0`, its magnitude is comparable to `q`. Otherwise `u != 0` and its magnitude is exactly `|u|q E_n`. Independence permits at most one form of the second type. Since `E_n -> 0`, the product of the two magnitudes is at least a fixed positive constant times `q^2 E_n`.

At two, `|q|_2=1` and `Q_n -> -y0`. A form not vanishing on `(-y0,1)` eventually has fixed nonzero magnitude; a form vanishing there has magnitude `|u|_2 2^{-S_n}`. Again at most one can vanish on that direction. The pair therefore contributes at least a fixed positive constant times `2^{-S_n}`.

At three, `|A_n|_3=1` and `|q|_3=3^{-n}`. A form with nonzero `A` coefficient has eventually constant nonzero magnitude, by the ultrametric inequality. A form proportional to `q` has magnitude a fixed constant times `3^{-n}`. Independence permits at most one such form. The pair contributes at least a fixed positive constant times `3^{-n}`. Multiplication proves the first inequality, and `E_n=m_n T_n` proves the second. □

The natural forms attain the lower-bound scale exactly:

\[
 (A-\alpha q,q)_{\infty},\quad
 (A+y_0q,q)_2,\quad(A,q)_3
 \quad\Longrightarrow\quad
 \mathscr P_n=3^nE_n2^{-S_n}=T_n>1.
\]

The rational height `H(Q_n)` is comparable to `3^n`; hence the normalized product is bounded below by a fixed multiple of `H(Q_n)^{-2}`. No fixed legal choice of these rank-two forms at these three places can supply an extra fixed power of height.

**Scope.** This does not treat moving forms, extra primes with new divisibility, polynomial or higher-dimensional coordinates, or different rational approximants. Fixed coefficient rescaling changes only `C`.

## 3. A general periodic tail and its actual-source divisibility

Let `V=(b_1,...,b_l)` be a fixed nonempty valuation block, `s=sum b_j`, and

\[
 C_V=\sum_{j=1}^{\ell}3^{\ell-j}
       2^{b_1+\cdots+b_{j-1}},
 \qquad c_V=\frac{C_V}{3^{\ell}-2^s}=\frac ud,
 \tag{3.1}
\]

where the last fraction is reduced and `d>0`. Unique factorization ensures `3^l != 2^s`. Both `u` and `d` are odd, and neither is divisible by three. The rational 2-adic seed of `V^infinity` is `-c_V`. When `2^s<3^l`, `c_V` is also its positive real series sum. The rational formula remains valid for `2^s>3^l`; its sign is then negative.

For the original orbit define

\[
 R_n(c)=Q_n+c m_n
       =\frac{dA_n+u2^{S_n}}{d3^n}.
 \tag{3.2}
\]

For every fixed `c` of this form,

\[
 R_n(c)\to\alpha\quad\text{in }\mathbb R,
 \qquad R_n(c)\to-y_0\quad\text{in }\mathbb Q_2,
 \tag{3.3}
\]

and the exact errors are

\[
 \alpha-R_n(c)=m_n(T_n-c),\qquad
 R_n(c)+y_0=m_n(y_n+c).
 \tag{3.4}
\]

Assume `d y_n+u != 0`, as holds for all sufficiently large `n`. Put

\[
 e_n=v_2(dy_n+u),\quad v_n=v_3(dy_n+u),\quad
 \tau_n=\min(n,v_n).
\]

Since `u,d,y_n` are odd, `e_n>=1`. The exact dyadic precision is

\[
 |R_n(c)+y_0|_2=2^{-S_n-e_n}.
 \tag{3.5}
\]

The denominator cancellation is equally explicit. Let `N_n=dA_n+u2^{S_n}`. Since `gcd(N_n,d)=1`, and

\[
 N_n+d y_0 3^n=2^{S_n}(d y_n+u),
\]

one has

\[
 \gcd(N_n,d3^n)=3^{\tau_n}.
\]

Consequently the reduced denominator is exactly

\[
 D_n=d3^{n-\tau_n},\qquad
 P_n=N_n/3^{\tau_n},\qquad R_n=P_n/D_n.
 \tag{3.6}
\]

For fixed `c`,

\[
 H(R_n)=\max(1,|R_n|)D_n\asymp_c d3^{n-\tau_n}.
 \tag{3.7}
\]

In fact `n-tau_n -> infinity`. Otherwise a subsequence of `R_n` would have bounded rational height, hence a further constant subsequence. Its real and dyadic limits in (3.3) would force the same rational to equal both `alpha` and `-y0`, which is impossible. In particular `v_n<n` and `tau_n=v_n` eventually.

These formulas hold for any fixed rational `c=u/d` with `u,d` odd and `gcd(d,3)=1`; the periodic-block representation explains how `e_n` records actual word agreement.

## 4. What repeated blocks do—and what they do not do

If the actual valuation block at `n` is `V`, the finite affine identity gives

\[
 y_{n+\ell}+c=\frac{3^\ell}{2^s}(y_n+c),
 \qquad R_{n+\ell}(c)=R_n(c).
 \tag{4.1}
\]

At such a block boundary,

\[
 e_{n+\ell}=e_n-s,\qquad v_{n+\ell}=v_n+\ell.
 \tag{4.2}
\]

Thus `S_n+e_n`, `n-v_n`, and the part of `d y_n+u` prime to six stay constant across complete repeated copies. The approximant itself stays constant. A run of repeated copies is one rational approximation with a long agreement window; it is not an automatically growing collection of distinct approximants.

By the exact isometry between binary parity cylinders and 2-adic source precision, the actual code starts with `k` full copies of `V` at time `n` if and only if

\[
 e_n\ge ks+1.
 \tag{4.3}
\]

Indeed `k` copies prescribe `ks` shortcut bits and the following odd bit, and the reference seed `-c` follows `V^infinity`. Hence the maximum number of full initial copies is

\[
 \left\lfloor\frac{e_n-1}{s}\right\rfloor.
\]

The eventual-periodic seed argument itself is already in `rational_tails.tex`; equations (3.5)–(4.2) keep the exact source divisibility and reduced denominator together. For `V=(1)`, these are the plateau quantities of paper 168/v1, not a new plateau construction.

## 5. Exact product for the changed approximants

For sufficiently large `n`, define the positive integer

\[
 h_n=\frac{d y_n+u}{2^{e_n}3^{v_n}}.
 \tag{5.1}
\]

It is prime to six. At the reduced primitive vector `(P_n,D_n)`, use

\[
 (P-\alpha D,D)_\infty,\qquad
 (P+y_0D,D)_2,\qquad(P,D)_3,
\]

and also coordinate forms `(P,D)` at every prime dividing the **fixed** denominator `d`. Their complete product is exactly

\[
 \boxed{\quad
 \mathscr P_n(c)
 =D_n|\alpha-R_n(c)|2^{-S_n-e_n}
 =d\,3^{-v_n}2^{-e_n}|T_n-c|
 =\frac{h_n|\alpha-R_n(c)|}{y_0+R_n(c)}.
 \quad}
 \tag{5.2}
\]

All denominators and local factors are included: the real pair contributes `D_n^2 |alpha-R_n|`, the dyadic pair contributes `2^{-S_n-e_n}`, the ternary pair contributes `3^{-(n-v_n)}`, and the additional fixed primes contribute `1/d`.

If only `{infinity,2,3}` is used, the product is `d` times (5.2), namely

\[
 \mathscr P_n^{\{\infty,2,3\}}(c)
 =d^2\,3^{-v_n}2^{-e_n}|T_n-c|.
 \tag{5.3}
\]

For a **moving** block `V_n`, its reduced denominator `d_n` cannot be dropped: adjoining all its prime divisors generally creates a moving set of places. Formula (5.3), with its full `d_n^2` cost, is the appropriate fixed-three-place calculation whenever `v_n<n`. The boundary case `v_n>=n` adds the factor `|P_n|_3` and needs separate handling. Nor may moving block coefficients be treated as fixed theorem coefficients without an additional reduction.

Unlike the raw-sum product, (5.2) has no automatic positive constant lower bound from the first omitted summand. The arithmetic quantity needing control is now the part of the shifted state `d y_n+u` prime to six, multiplied by the real approximation error.

For the all-one center `c=1`, write `k=v2(y_n+1)`, `v=v3(y_n+1)`, and let `j=n+k-1` be the last index of that run of valuation-one transitions. Then `R_j(1)=R_n(1)`, `v2(y_j+1)=1`, and `v3(y_j+1)=v+k-1`. If

\[
 y_j+1=2\,3^{v+k-1}w,
\]

the unchanged approximation product may be written

\[
 \mathscr P_n(1)=\mathscr P_j(1)
 =\frac{T_j-1}{2\,3^{v+k-1}}
 =\frac{w(T_j-1)}{y_j+1}.
 \tag{5.4}
\]

This displays the exact tradeoff after the repeated-one prefix has been removed; those repetitions do not themselves create distinct improving approximants.

## 6. A precise conditional consequence for algebraic real limits

**Proposition 2.** Fix `c` as above. If the real limit `alpha` is algebraic, then for every `epsilon>0`, for all sufficiently large `n`,

\[
 \mathscr P_n(c)>H(R_n(c))^{-\epsilon}.
 \tag{6.1}
\]

Equivalently, an infinite subsequence satisfying the reverse inequality for some fixed positive `epsilon` would prove `alpha` transcendental.

**Proof.** All places, forms, and coefficients are fixed, and the pairs are independent. Apply Schlickewei's Subspace Theorem to the primitive integer vectors `(P_n,D_n)`. It places every vector violating (6.1) in finitely many proper rational subspaces of dimension two, hence finitely many rational lines. A fixed line has a fixed ratio `P_n/D_n`. By (3.3), no fixed rational ratio occurs for infinitely many `n`: it would have to equal both limits. Thus only finitely many violations exist. This also handles rational `alpha`; zero real errors can occur only finitely often by the same two-limit argument. □

The precise theorem normalization is Theorem 2.3 in Yuri Bilu, *The Many Faces of the Subspace Theorem*, author manuscript <https://arxiv.org/pdf/0907.2098>, pp. 967-04–05. It is the same theorem normalization already audited in the repository's paper173 component.

This is a usable conditional interface, not an unconditional conclusion about `alpha`. Two missing inputs remain:

1. To contradict algebraicity, show that the exact source cofactors and real errors in (5.2) beat a fixed power of the **reduced** height infinitely often.
2. To exclude the orbit rather than prove transcendence of its real limit, independently obtain algebraicity or another theorem applicable to that limit. Neither follows from real convergence, dyadic integrality, or the displayed source identity.

For example, the proved future-minimum estimate gives `|alpha-R_n(c)| <= C_c M_n^{-1/40}` for fixed `c`, where `M_n=min_{j>=n} y_j`. This alone supplies no power of `H(R_n)` and no useful bound on `h_n`. A quantitative assertion about either parameter must be stated and proved separately.

## 7. An unconditional fixed-prime restriction for every positive center above one

The shifted-state argument in `../root/SHIFTED_STATE_S_UNITS.md` extends to the other positive periodic centers. This extension uses the same published Evertse–Schlickewei–Schmidt theorem and no assumption on `alpha`.

**Proposition 3.** Fix a reduced positive rational `c=u/d>1`, with `u,d` positive integers. Let `S` be any finite prime set containing two, and put `s=|S|`. There are at most

\[
 \exp\bigl(18^9(2s+2)\bigr)
 \tag{7.1}
\]

positive odd Syracuse transitions `2^a y'=3y+1`, `a>=1`, for which both `d y+u` and `d y'+u` are `S`-smooth. Consequently, on a nonrepeating positive orbit, the largest prime factor of

\[
 (d y_n+u)(d y_{n+1}+u)
\]

tends to infinity. This concerns every successive pair, not only the exits from valuation-one runs.

**Proof.** Put `z=dy+u`, `z'=dy'+u`, and `K=3u-d>0`. The source recurrence gives

\[
 3z+u2^a-2^a z'=K.
 \tag{7.2}
\]

Apply the unit-equation theorem to the fixed coefficient triple `(3/K,u/K,-1/K)` and variable triple `(z,2^a,2^a z')` in the group `U_S x <2> x U_S`, of rank `2s+1`. The first two evaluated terms are positive, and the first is greater than one. The only remaining possible two-term cancellation would require the second evaluated term to equal one, or

\[
 2^a=3-d/u.
\]

Its right-hand side lies strictly between two and three, so it cannot be a positive integral power of two. Thus every such solution is nondegenerate. The triple determines `(y,a,y')` uniquely, and the stated count follows. Distinct states in a nonrepeating orbit yield distinct transitions, proving the last assertion. □

No primes from `u`, `d`, or `K` have been silently adjoined: they occur in the fixed coefficients, while the theorem's group contains only the displayed variables. For `c=1`, the same proof has precisely the degenerate case `a=1`; excluding it recovers the exit theorem in the companion note. Every positive periodic center other than the all-one center satisfies `c>1`, so the proposition applies directly to the positive centers in (3.1).

The external theorem is Theorem 1.1 of J.-H. Evertse, H. P. Schlickewei, and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), 807–836, primary author manuscript <https://arxiv.org/pdf/math/0409604>. Its hypotheses and rank normalization are audited in the companion note.

This excludes finite-prime descriptions of these shifted cofactors. It supplies no growth rate for their sizes and no contradiction for an orbit whose shifted states continue to acquire new primes.

For each fixed prime bound, the indices where `d y_n+u` has a prime factor exceeding that bound have lower asymptotic density at least one half, since every sufficiently late adjacent pair contains such an index. The center must stay fixed; choosing a new center at each orbit index is outside the conclusion.

## 8. Relation to the other drafts

The all-fixed-form obstruction closes the freedom to replace the original six forms while retaining the same two coordinates and the same three places. The periodic-tail calculation changes the approximant and therefore is outside that obstruction. Its exact product identifies a concrete arithmetic target rather than assuming that denominator cancellation is automatically a gain. `PADE_AUDIT.md` treats the other proposed way to change approximants and shows why formal Padé order is insufficient without an evaluation-specific certificate.

Source files inspected: `research_report/sections/background_approximation.tex`, `approximation_audit.tex`, `rational_tails.tex`; `research_directions/structured-parity-approximation/paper173/subspace/{COMPRESSION_TARGET,NEXT_INTERFACE,SUBSPACE_AUDIT}.md`; and `research_directions/orbit-code-separation/FORWARD_TWO_COMPLETIONS.md`.
