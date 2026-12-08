# Effective prime escape at the required near-target visits

Date: 8 December 2026. Baseline: merged PR #29 at
`2276b243f2dfa5555e2abce3d4abfb1e8b108393`.

## Result and role

The preceding occupation theorem forces linearly many shallow visits for
any actual failure of the declared aggregate-loss test. The new
[order theorem](dynamics/ORDER_RIGIDITY_AND_RETURNS.md) makes those actual
states distinct on the retained horizon. Together with a classical
two-variable unit-equation bound, these facts give an **effective positive
proportion of visits escaping every center in a finite dictionary over a
specified prime pool**.

The prime pool may vary with the source. The result remains asymptotic
when its cardinality grows sufficiently slowly: `2^(16|S|)=o(m)` suffices.
There is no assumption that a survivor is smooth, and no conclusion that
it is excluded. Instead, the theorem specifies arithmetic complexity that
any actual survivor must possess. A contrary source-dependent coverage
or prime-support bound would now give an explicit contradiction.

This is a finite-horizon, bounded-height-range consequence. It strengthens
the earlier finite-center discussion, whose general orbit argument gave
no positive-density or effective last-exception threshold. It does not
make such a statement for arbitrary unbounded orbits.

## 1. The complete retained contract

Use the source, target, prefix, horizon, guards, critical total, feasibility
conditions, and no-suffix central band in
[INTERRUPTED_ENVELOPES.md](../switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md).
In particular,

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
z=(3^{L+2}+13)/128,\quad p=16,\quad S_p=51,\quad
n=\lfloor17L/8\rfloor,\quad m=n-p,\\
d=\lfloor3m/4\rfloor,\quad q=p+d,\quad
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad\kappa=\log_2 3.
\end{gathered}
\tag{1}
\]

Take the **actual** feasible prefix through `q`, and suppose it fails the
strict aggregate-loss test. Every actual full critical-total central-band
survivor has this property. Let

\[
p<i_1<\cdots<i_E\le q,\qquad \delta_{i_h}=U_{i_h}-S_{i_h}\le3
\tag{2}
\]

be all its shallow visits. Write `Y_h=y_(i_h)` for the actual states.
The frozen [weighted occupation theorem](../switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md)
and the new order theorem give

\[
N\le Y_h<17N,\qquad Y_h\text{ pairwise distinct},\qquad
E>\mathsf a m-\mathsf b,
\quad \mathsf a=\frac{233093}{9000000},\quad
\mathsf b=\frac{21603677}{1000000}.
\tag{3}
\]

At these visits the original coefficients belong to `(1,16)`. For a
consecutive return of odd length `ell` and total valuation `w`, this gives

\[
\max\{\ell,\lfloor\ell\kappa\rfloor-3\}
\le w\le\lfloor\ell\kappa\rfloor+4.
\tag{4}
\]

All intermediate guards are inherited from the actual prefix. No new
suffix, terminal total, or source congruence is inferred from (3)--(4).

## 2. Center coverage and the two-variable input

Fix a nonempty finite dictionary `C` of rationals `c=u_c/v_c>=1` in
reduced form, with positive odd numerators and denominators. Put

\[
c_-=\min C,\quad c_+=\max C,\quad
Z_c(y)=v_c y+u_c.
\]

Let `S` be a finite set of rational primes containing 2 and put
`sigma=|S|`. A state is covered if `Z_c(y)` is `S`-smooth for at least
one `c in C`. Denote by `U(C,S)` the number of selected visits that are
uncovered. Thus at every uncovered visit **each** shifted numerator has
a prime outside `S`; the prime need not be the same for different centers.

The external input is Beukers--Schlickewei, Theorem 1.1: the equation
`X+Y=1` has at most `2^(8R+8)` solutions in the rational closure of a
finitely generated subgroup of `(C*)^2` of rank `R`. The
[author manuscript](https://www.researchgate.net/profile/F-Beukers/publication/27708784_The_equation_xy1_in_finitely_generated_groups/links/53e731ea0cf25d674ea587e4/The-equation-x-y1-in-finitely-generated-groups.pdf)
states this on its first page. Publication details and access provenance
are in [SOURCES.md](SOURCES.md).

### Lemma 1. Uniform count for a fixed nonzero return defect

Fix a positive valuation word `A`, with length `ell`, total `w`, and
ordered numerator `B`, and fix `c,c' in C`. Define

\[
\Delta_A(c,c')=B+2^w c'-3^\ell c.
\tag{5}
\]

If this defect is nonzero, at most `2^(16 sigma+16)` distinct actual
return pairs of word `A` have both corresponding shifted numerators
`S`-smooth.

**Proof.** Write `v=v_c,u=u_c,v'=v_(c'),u'=u_(c')`. From
`2^w y'=3^ell y+B`, the shifted equation is

\[
2^w v Z_{c'}(y')-3^\ell v' Z_c(y)
=vv'\Delta_A(c,c')=:T\ne0.
\tag{6}
\]

Dividing by `T` gives `a Z'+b Z=1` with two fixed nonzero rational
coefficients. The positive rational `S`-unit group has rank `sigma`;
its product with itself has rank `2 sigma`. Adjoining the **one**
coefficient pair `(a,b)` increases the rank by at most one. Every scaled
solution `(a Z',b Z)` lies in that group, hence in its rational closure.
The cited theorem gives `2^(8(2 sigma+1)+8)=2^(16 sigma+16)` solutions.
Scaling and `Z_c(y)=v y+u` are injective, so the same bound counts return
pairs. Coefficient primes are not added individually to `S`; the extra
generator and its rank cost are explicit. QED.

For two nonzero variables, the only proper nonempty subsums are the
individual nonzero terms. The zero-defect case `T=0` is deliberately
excluded here and handled by the next lemma.

## 3. Zero-defect chains cannot remain in the near-target range

Set

\[
\eta_C=\frac{3c_+}{3c_+-1}>1,\qquad
R_C=\min\{k\ge1:\eta_C^k\ge17c_+/c_-\}.
\tag{7}
\]

This is an effective integer determined by rational power comparisons.

### Lemma 2. A bounded number of covered vertices per zero chain

A consecutive chain of selected visits with assigned centers in `C`
and zero defect at every connecting return has at most `R_C` vertices.
This statement allows arbitrary positive return lengths and valuations.

**Proof.** For a zero-defect return, (5) gives
`2^w c'=3^ell c-B>0`. Its state equation therefore implies

\[
\frac{(y'+c')/c'}{(y+c)/c}
=\frac{3^\ell c}{2^w c'}
=\frac1{1-B/(3^\ell c)}
\ge\frac1{1-1/(3c_+)}=\eta_C.
\tag{8}
\]

The inequality uses `B>=3^(ell-1)` and `c<=c_+`. On the other hand,
all selected states and centers obey

\[
1+N/c_+\le (y+c)/c<1+17N/c_-.
\]

The ratio of any two such quantities is strictly less than
`17c_+/c_-`. A chain with `R_C` edges contradicts (7)--(8), leaving
at most `R_C-1` edges and `R_C` vertices. QED.

For `C={1}`, `eta_C=3/2` and `R_C=7`, since
`3^6<17*2^6` and `3^7>17*2^7`. Here zero defect is also equivalent
to the word containing only valuations one, as proved in the
[prime-support note](source/SHALLOW_PRIME_SUPPORT.md).

The bounded near-target range is essential. A zero-defect shadow can be
arbitrarily long when its states are permitted to grow through a larger
multiplicative height range. No uniform zero-chain bound on an arbitrary
orbit is asserted.

## 4. An explicit escape count

Fix a positive integer `D`, and put

\[
W_D=\lfloor D\kappa\rfloor+4,\qquad
B_D=\left\lfloor\frac{d-1}{D+1}\right\rfloor,\qquad
F_D(C,\sigma)=|C|^2\,2^{W_D+16\sigma+16}.
\tag{9}
\]

The logarithmic floor in `W_D` can be evaluated by the exact bit length
of `3^D`; the bound is independent of the numerical values of the primes.

### Theorem 3. Effective simultaneous prime escape

Under the complete actual loss-failure hypotheses,

\[
\boxed{\quad
U(C,S)\ge
\frac{E-R_C(1+B_D+F_D(C,\sigma))}{R_C+1}
>
\frac{\mathsf a m-\mathsf b-R_C(1+B_D+F_D(C,\sigma))}{R_C+1}.
\quad}
\tag{10}
\]

Take the maximum with zero and round a strict rational lower bound by
`floor(bound)+1` when an integer certificate is wanted.

**Proof.** When `E>=2`, consecutive selected visits have total span at
most `d-1`, so at most `B_D` of their gaps have length greater than `D`.
For `E<=1` there are no gaps and this bound still holds. Every
remaining word has total at most `W_D` by (4). There are `2^(W_D)-1`
positive compositions of all totals from one to `W_D`, so the relevant
short return dictionary is smaller than `2^(W_D)`.

Choose one smooth center at each covered vertex. For each short word
and ordered center pair, Lemma 1 bounds the nonzero-defect covered
returns. Their starting states are distinct by the order theorem, so
they are distinct solutions, even when the same word occurs repeatedly.
There are fewer than `F_D(C,sigma)` such edges in total.

Delete the `U(C,S)` uncovered vertices from the path of selected visits.
Then delete long edges and nonzero-defect edges between its remaining
covered vertices. This produces at most
`U(C,S)+1+B_D+F_D(C,sigma)` covered components. Each remaining component
is a zero-defect chain and has at most `R_C` vertices. Thus

\[
E-U(C,S)\le R_C\bigl(U(C,S)+1+B_D+F_D(C,\sigma)\bigr).
\]

Rearrangement and (3) give (10). Empty selected sets or components satisfy
the same inequality; no artificial return is added in those cases. QED.

This combines count bounds, not bounds on the largest unit-equation
solution. The cutoff supplied by (10) is consequently effective even
though the earlier infinite-orbit escape proof had no effective
last-exception threshold.

### Corollary 3.1. A concrete positive linear coefficient

Take `D=64 R_C-1`. Since `d<=3m/4`,

\[
\boxed{\quad
U(C,S)>
\frac{(\mathsf a-3/256)m-\mathsf b
      -R_C(1+F_D(C,\sigma))}{R_C+1},
\qquad
\mathsf a-3/256=\frac{510497}{36000000}>0.
\quad}
\tag{11}
\]

For every fixed dictionary and fixed bound on the number of available
primes, this is a positive linear lower bound after its explicit constant
threshold. The prime identities may be chosen separately for each source.

## 5. Growing prime pools and large prime factors

For a sequence of actual loss failures with `m` tending to infinity,
keep `C` fixed but allow arbitrary prime pools `S_m`, even selected after
the trajectory is known. If

\[
2^{16|S_m|}=o(m),
\tag{12}
\]

then

\[
\boxed{\quad
\liminf\frac{U(C,S_m)}m\ge\frac{\mathsf a}{R_C+1}>0.
\quad}
\tag{13}
\]

**Proof.** For each fixed `D`, (12) makes `F_D(C,|S_m|)/m` tend to
zero, while `B_D/m<=3/(4(D+1))`. Divide (10) by `m` and take the
lower limit to get
`[mathsf a-3 R_C/(4(D+1))]/(R_C+1)`. This holds for every fixed `D`;
letting that bound increase with `D` proves (13). The word dictionary
was fixed before each lower-limit argument. No moving-dictionary unit
bound or limit exchange is hidden in the proof. QED.

For example, `|S_m|<=floor(log_2(m)/32)` implies
`2^(16|S_m|)<=sqrt(m)`, so it satisfies (12). More generally any fixed
coefficient below `1/16` in front of `log_2(m)` works.

Take `S_m` to be all primes at most
`B_m=floor(log_2(m)/32)`, when `B_m>=2`. Its cardinality is at most
`B_m`, without using a prime-counting theorem. Equations (10)--(13) imply
that a positive proportion of the selected near-target visits have,
**for every center in C**, a prime factor greater than `B_m` in their
shifted numerator. This is conditional on the actual survivor or loss
failure. It does not claim such visits exist for a parameter whose
trajectory has already descended or failed the barriers.

For `C={1}`, (13)'s coefficient is
`233093/72000000`. The separate support theorem gives the stronger
direct full-coverage consequence: an actual nonbase survivor requires at
least `floor(r/16)` distinct primes in the union of the `Y_h+1` supports.
Neither result supplies an upper bound on that union or excludes the
unrestricted prescribed trajectory.

## 6. Scope and the next proof obligation

The order theorem now supplies distinctness, and the return equation
supplies an explicit nondegeneracy split. Smoothness is not supplied:
the conclusion forces many visits outside any too-small pool. A finite
return alphabet alone therefore cannot complete the old fixed-prime
phase argument. The source-specific route would need an independently
proved arithmetic upper bound or coverage fraction that contradicts
(10), not an assumption that all shifts use a convenient prime set.

The cap-cover route remains separate. The
[canonical cover analysis](cover/CANONICAL_CAP_COVERS.md) gives an exact
capacity and score certificate, but not a theorem forcing the actual
source to pass it. Neither the new prime escape nor the cover diagnostics
settle the remaining central band, other totals or bands, or uniform
coefficient crossing. All target and horizon guards remain unchanged.

## Verification

`verify_prime_escape.py` records exact finite controls for the shifted
return equation, coefficient-rank bookkeeping, zero-defect growth and run
constants, the vertex/edge deletion inequality, and the rational density
coefficients. Its receipt binds this note and the cited local dependencies.
Finite tests do not verify the Beukers--Schlickewei theorem or the inherited
Rhin estimate; those remain separately attributed published inputs.
