# Effective prime-support growth at shallow survivor visits

Date: 8 December 2026. Baseline: merged PR #29, main at
`2276b243f2dfa5555e2abce3d4abfb1e8b108393`.

## Result and role

Every actual survivor of the retained critical central band must have
many distinct prime factors among the integers `y_i+1` at its exposed
shallow checkpoints. More precisely, their combined prime support has
size at least

\[
\boxed{\quad
\max\left\{0,\left\lfloor\frac{3r-866}{32}\right\rfloor+1\right\}.
\quad}
\tag{1}
\]

The count is over the union of prime factors, not the factors of each
individual shifted state. For every nonbase certified parameter this
implies the simpler bound `floor(r/16)`. The same conclusion holds for an actual
feasible failure of the strict aggregate-loss test under its full
retained hypotheses. A fixed bound on this union would therefore give
an explicit conditional exclusion for sufficiently large `r`.

This is a new quantitative consequence of shallow occupation, the new
order-rigidity theorem, and a newly checked published two-variable
unit-equation bound of Beukers and Schlickewei. It does
not establish a contrary upper bound on the primes, construct a cap
cover, or exclude the prescribed source. Introducing new primes is
compatible with all the proved survivor conditions. The constants are
conservative and are not claimed optimal.

## 1. Retained contract and two inputs

Use the complete source, target, guard, feasibility, critical-total,
endpoint, and no-suffix band contract of
[INTERRUPTED_ENVELOPES.md](../../switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md).
In particular,

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
z=(3^{L+2}+13)/128,\quad p=16,\quad S_p=51,\\
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad d=\lfloor3m/4\rfloor,
\quad q=p+d,\\
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\delta_i=U_i-S_i,\quad\kappa=\log_2 3.
\end{gathered}
\tag{2}
\]

The actual odd checkpoints `y_i` have positive exact valuations and
retain the original-target barriers. Select all exposed shallow visits:

\[
p<i_1<\cdots<i_E\le q,\qquad\delta_{i_a}\le3.
\]

The frozen [weighted occupation theorem](../../switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md),
Corollaries 1.1--1.2, implies for every actual feasible loss failure that

\[
E>\frac{233093}{9000000}m-\frac{21603677}{1000000},
\qquad N\le y_{i_a}<17N.
\tag{3}
\]

The new [order-rigidity theorem](../dynamics/ORDER_RIGIDITY_AND_RETURNS.md),
Corollary 2.1, proves that these actual states are pairwise distinct on
the retained horizon. Its dependence on the already audited Rhin bound
remains explicit. No nonrepetition assumption about an infinite orbit
is added here.

For consecutive selected visits put

\[
D_a=i_{a+1}-i_a,\qquad w_a=S_{i_{a+1}}-S_{i_a}.
\]

Their complete intervening word `W_a` has length `D_a`, total `w_a`,
and ordered numerator `B(W_a)`. All intermediate valuations remain in
that word; a return is not treated as one odd step. Since both endpoint
coefficients are in `(1,16)`,

\[
|D_a\kappa-w_a|<4.
\tag{4}
\]

## 2. Positive density of short returns with nonzero shifted defect

For any positive valuation word `W` of length `D` and total `w`, define

\[
\mathcal E(W)=B(W)+2^w-3^D.
\tag{5}
\]

### Lemma 1. The zero-defect words are precisely the all-one words

One has `mathcal E(W)>=0`, with equality if and only if every valuation
in `W` is one. For an actual return along a zero-defect word,

\[
y'+1=(3/2)^D(y+1).
\tag{6}
\]

**Proof.** For the empty word use `B=0,D=w=0`, so the defect is zero.
Appending a valuation `a>=1` gives

\[
\mathcal E(Wa)=3\mathcal E(W)+2^w(2^a-2).
\tag{7}
\]

Every term on the right is nonnegative. Equality persists precisely
when the preceding defect is zero and `a=1`. Equation (6) follows
from `2^w y'=3^D y+B(W)`, with `w=D` and
`B(W)=3^D-2^D`. QED.

Call a selected return **short** if `D_a<=255`. Let `F` count short
returns with nonzero defect, and let `B_long` count all returns with
`D_a>=256`, regardless of their defect.

### Lemma 2. Effective count of short nonzero returns

For every actual feasible loss failure,

\[
\boxed{\quad
F>\frac{110909}{144000000}m-\frac{28603677}{7000000}.
\quad}
\tag{8}
\]

In particular, for `m>=20000`,

\[
\boxed{\quad F>m/2000.\quad}
\tag{9}
\]

**Proof.** All selected shifted states lie in `[N+1,17N+1)`, whose
endpoint ratio is less than 17. Seven consecutive zero-defect return
edges would multiply `y+1` by at least `(3/2)^7>17`, by (6), which is
impossible. Thus every consecutive zero-defect chain has at most six
edges and seven vertices.

Delete the `F` short nonzero edges and all `B_long` long edges from
the selected chain. The remaining components consist of zero-defect
edges and have at most seven vertices. Therefore

\[
E\le7(1+F+B_{\rm long}).
\tag{10}
\]

This weak inequality also covers an empty selected chain. If `E>=2`,
the sum of all return lengths is `i_E-i_1<=d-1`, so

\[
B_{\rm long}\le\left\lfloor\frac{d-1}{256}\right\rfloor
<\frac{3m}{1024}.
\]

If `E<=1`, there are no return edges and `B_long=0`; the same bound
holds because `d>=1` throughout the retained contract.

Combine this with (3) and (10). The slope and constant are exactly

\[
\frac{233093}{63000000}-\frac3{1024}
=\frac{110909}{144000000},\qquad
1+\frac{21603677}{7000000}=\frac{28603677}{7000000},
\]

proving (8). The difference between its right side and `m/2000`
is increasing in `m` and at `m=20000` equals
`83020657/63000000>0`. This proves (9). QED.

No sign-change theorem is needed for this count. Nonzero defect allows
either coefficient direction; all intermediate actual states and
valuations remain included.

## 3. A finite unit-equation bound using only shallow endpoints

Let `mathcal S` be a finite set of primes containing every prime factor
of the shifted shallow states `y_(i_a)+1`, and put `sigma=|mathcal S|`.
No smoothness is assumed for intermediate states between these visits.

The external input is Beukers--Schlickewei, **Theorem 1.1** of
*The equation x+y=1 in finitely generated groups*,
[Acta Arithmetica 78 (1996), 189--199](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/78/2/109078/the-equation-x-y-1-in-finitely-generated-groups),
DOI `10.4064/aa-78-2-189-199`. The theorem was inspected in the
[author manuscript](https://www.researchgate.net/profile/F-Beukers/publication/27708784_The_equation_xy1_in_finitely_generated_groups/links/53e731ea0cf25d674ea587e4/The-equation-x-y1-in-finitely-generated-groups.pdf),
page 1 (a copy dated 8 January 2007); the publication metadata and the
indexed published page 189 agree on the theorem. It bounds the number
of solutions to `X+Y=1` in the rational-power closure of a finitely
generated subgroup of `(C*)^2` of rank `rho` by `2^(8rho+8)`.

This is a new published input for the present sharper bound, not a new
proof of the unit theorem or a theorem inferred from numerical checks.
The fixed coefficients below require an explicit additional group
generator; their primes must not be silently counted as free units.

### Theorem 3. Effective support inequality

The short nonzero-return count satisfies

\[
\boxed{\quad F<2^{16\sigma+424}.\quad}
\tag{11}
\]

Whenever `F>0`, this implies

\[
\boxed{\quad
\sigma>\frac{\log_2 F-424}{16}.
\quad}
\tag{12}
\]

**Proof.** For a short return, (4) and the exact integer comparison
`3^255<2^405` imply `w<409`, hence `w<=408`. The number of positive
valuation words of total at most 408 is
`sum_(w=1)^408 2^(w-1)=2^408-1`. Restricting their lengths, endpoints,
or defects only reduces that number.

Fix one nonzero-defect word. Writing `Z=y+1`, `Z'=y'+1`, its actual
endpoint equation is

\[
2^wZ'-3^DZ=\mathcal E(W)>0.
\tag{13}
\]

Divide by the fixed nonzero right side and put
`a=2^w/mathcal E(W)`, `b=-3^D/mathcal E(W)`. The pair
`(aZ',bZ)` satisfies `X+Y=1`. It lies in the group generated by
`U_mathcalS x U_mathcalS` and the single coefficient pair `(a,b)`.
The first group has rank `2sigma`; adjoining one element raises rank by
at most one, even when that element contains many prime factors.
Thus the generated group has rank at most `2sigma+1`. It is contained in
its rational-power closure, to which Theorem 1.1 applies. The number
of pairs for this word is therefore at most

\[
2^{8(2\sigma+1)+8}=2^{16\sigma+16}.
\]

Both coefficients are nonzero, so coordinate scaling is injective and
does not identify different endpoint pairs. The possibly negative
second coefficient is permitted in the theorem's complex multiplicative
group; it causes no positivity or torsion problem.

The selected starting states are distinct by order rigidity, so their
return occurrences give distinct pairs when the word is fixed. Summing
over fewer than `2^408` words proves (11); taking base-two logarithms
gives (12). Primes in the fixed coefficients, including the defect,
are charged by the one extra generator and are not added to `mathcal S`.
QED.

## 4. A simple residual-parameter consequence

Let `sigma_sh(r)` be the number of distinct primes dividing at least one
`y_i+1` at the exposed shallow checkpoints. The empty union has size
zero. Every actual feasible loss failure satisfies

\[
\boxed{\quad
\sigma_{\rm sh}(r)\ge
\max\left\{0,\left\lfloor\frac{3r-866}{32}\right\rfloor+1\right\}.
\quad}
\tag{14}
\]

**Proof.** For `r>=4`, put `a=3^r>=81`. The exact identity

\[
m=4a-14+\left\lfloor\frac{2a+1}{8}\right\rfloor
\]

shows `m>=4a`. For `r>=8`, one also has `m>=27870>20000`.
Consequently (9) gives `F>3^r/500`. By (12),

\[
\sigma_{\rm sh}(r)>
\frac{r\kappa-\log_2 500-424}{16}
>\frac{3r-866}{32}.
\tag{15}
\]

Here `kappa>3/2` follows from `3^2>2^3`, and
`log_2 500<9` follows from `500<2^9`. Integer rounding proves
(14) when `r>=8`. For `4<=r<8` its right side is zero, so the
claim holds trivially. QED.

For every `r>=834`, one has

\[
\frac{3r-866}{32}\ge\frac r{16}-1.
\]

Consequently `sigma_sh(r)>=floor(r/16)` throughout that range, including
every nonbase member of the certified progression.

At least `max(0,floor(r/16)-2)` of these primes are outside
`{2,3}`. More generally, if an independently proved source estimate
places every shallow `y_i+1` in a prime set of size at most `sigma_0`,
then

\[
3r\ge32\sigma_0+866
\]

excludes the retained central band. This displayed condition already
implies `r>=8`. The simpler sufficient condition
`r>=max(834,16(sigma_0+1))` follows from the rounded bound.
These are effective sufficient conditions; their upper-bound premise
is unproved.

The original source form matters through the retained contract and the
relation `m>=4*3^r`; the unit equation itself is a general arithmetic
statement. This result neither says that a fixed individual prime
eventually disappears nor that every shifted state has many primes.
It does not bound the last occurrence of any fixed unit solution.

## 5. Verification and remaining gap

`verify_source_support.py` independently checks the exact defect
identity and zero classification for finite positive words, the
seven-vertex chain accounting, the rational constants and cutoffs,
the finite word-count formula, actual return identities, and the
guarded base-source control. Its receipt binds this proof, its verifier,
and the frozen dependencies. The enormous uniform unit-equation bound
and the Rhin input used for distinctness are theorem inputs, not
conclusions of those finite checks.

The actual prescribed source is not shown to have bounded shallow
prime support, a qualifying interval cover, or a contrary occupation
upper bound. This result makes a fixed-prime restriction more precise
and rules out treating the finite return-word dictionary as such a
restriction. No earlier source, report, or historical receipt is
modified, and no historical suite or Lean replay is claimed here.
