# A source-dependent bound on constant-switch descriptions

Date: 8 December 2026.
Baseline: `81b9d1d63d1ec969c6fcbf0633e3c300237d70cd`.

## Status and role

This is an explicit specialization of the repository's established late
repetition theorem. It supplies a growing-length restriction on the
prescribed source's switch pattern. It is not a new logarithmic-form
estimate, does not exclude arbitrary switch patterns, and does not prove
descent. Its purpose is to make the remaining description cost precise
after the finite-pattern cylinder theorem.

The external arithmetic estimate is already proved and audited in
[`collatz_ordinal/parity_gap/arithmetic/RESULTS.md`](../../collatz_ordinal/parity_gap/arithmetic/RESULTS.md),
section 2, equation (8). The present argument uses that theorem as a
dependency; it does not change its constant or suppress the height cost
of the preceding prefix.

## 1. Source, clocks, and the repeated words

Retain the certified class and its actual prefix:

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,
\quad N=2^L-1,\quad H=(3^{L+2}+13)/64,\quad z=H/2.
\]

The canonical shortcut trajectory from `N` to `H` has length `L+6` and
odd count `L+2`. Normalization to `z` takes one even shortcut step. The
certified sixteen-valuation prefix then takes 51 more shortcut steps.
Its endpoint `x` is therefore at **tail time 52 measured from H**, or
original shortcut time `L+58` measured from `N`.

Suppose the actual continuation immediately after `x` has `Q>=1` slots,
each `(1,2)` or `(2,1)`. Encode these by `epsilon=0` or `1`, respectively.
Let `R>=1` be the number of maximal constant runs in this binary switch
sequence, so it has exactly `R-1` changes of switch type.

In chronological shortcut bits the two slots are

\[
V_0=110,\qquad V_1=101.
\]

Both have length three and odd count two. Their affine maps are

\[
F_{V_0}(y)=(9y+5)/8,\qquad F_{V_1}(y)=(9y+7)/8.
\]

Thus the late repetition theorem's signed coefficient difference is
`D=9-8=1`, and its nonvanishing expressions are `y+5` or `y+7`.
They are strictly positive at every actual positive source. There is no
fixed-point exception to remove and no need to assume a coefficient
crossing has not yet occurred. Independently, the finite decoder note
already proves the stronger original-target guards for these slots.

## 2. The cumulative description bound

Put `C=2*10^16` and

\[
M_r(Q)=C\bigl(r+1+\log(53+3Q)\bigr),
\]

where the logarithm is natural.

**Proposition.** Every actual slot prefix described above satisfies

\[
\boxed{\quad 55+3Q<55\,M_r(Q)^R.\quad}                 \tag{1}
\]

**Proof.** Let `q_a` be the number of completed slots after the first
`a` constant-switch runs, with `q_0=0` and `q_R=Q`. The corresponding
tail time measured from `H` is `u_a=52+3q_a`.

The next run is a repetition of `V_0` or `V_1`, with period length three.
The existing late repetition theorem gives

\[
u_a+6
 <C(u_{a-1}+3)\bigl(r+1+\log(u_{a-1}+1)\bigr)
 \le M_r(Q)(u_{a-1}+3).
\]

Dropping three from the left and iterating over the `R` runs yields

\[
u_R+3<M_r(Q)^R(u_0+3)=55M_r(Q)^R,
\]

which is (1). The preceding prefix remains charged through `u_(a-1)`;
the initial-source repetition estimate has not been restarted at each
switch. QED.

In particular, the number of constant-switch runs obeys the exact
logarithmic lower bound

\[
R>
\frac{\log((55+3Q)/55)}{\log M_r(Q)}.                  \tag{2}
\]

For any fixed positive `alpha`, if `alpha*L<=Q<=2L` along actual prefixes,
then

\[
\liminf_{r\to\infty}\frac{R\log r}{r}\ge\log3.       \tag{3}
\]

This is a conditional asymptotic statement along those prefixes: the
numerator in (2) is `r log3+O_alpha(1)`, and its denominator is
`log r+O(1)`. It does not assert that such a slot prefix exists for every
parameter, or turn the growing run count into a rejection.

## 3. An integer bound and an effective growing-length consequence

Assume additionally `Q<=2L`, and define the integer

\[
D_r=6\cdot10^{16}(r+1).
\]

For `r>=4` one has `L>=163`, and

\[
53+3Q\le53+6L<7L<7\cdot3^{r+1}.
\]

The elementary inequalities `log7<2` and `log3<4/3` give

\[
r+1+\log(53+3Q)
 <\frac73(r+1)+2\le3(r+1).
\]

Consequently (1) implies the integer-only bound

\[
\boxed{\quad 55+3Q<55D_r^R,\qquad
Q\le\left\lfloor\frac{55D_r^R-56}{3}\right\rfloor.
\quad}                                                \tag{4}
\]

The range `Q<=2L` is a premise of this simplification. It is not an
extension of the report's separate carry/guard equivalence to a longer
horizon; the late repetition theorem itself has no such horizon limit.

**Effective consequence.** If `r>=50(R+1)^2`, then

\[
\boxed{\quad Q<3^{r-1}.\quad}                         \tag{5}
\]

Equivalently, any actual prefix with
`3^(r-1)<=Q<=2L` must satisfy

\[
\boxed{\quad R>\sqrt{r/50}-1.\quad}                   \tag{6}
\]

**Proof.** Set `v=R+1` and `r_0=50v^2`. The exact comparisons

\[
6\cdot10^{16}<3^{36},\qquad51<3^4,\qquad55<3^4,
\qquad v\le3^{v-1}
\]

imply

\[
D_{r_0}<3^{40}v^2\le3^{2v+38}.
\]

Therefore `55D_(r_0)^R<3^(4+(v-1)(2v+38))`, and the exponent gap is

\[
50v^2-\bigl[4+(v-1)(2v+38)\bigr]
=48v^2-36v+34
=48(v-1)^2+60(v-1)+46>0.
\]

It follows that `55D_(r_0)^R<3^(r_0)`. This strict inequality propagates
to every larger integer `r`: the factor by which `D_r^R` grows is
`(1+1/(r+1))^R<e<3`, because `R<=r+1`, while `3^r` grows by three.
Now (4) gives `55+3Q<3^r`, which proves (5). Its contrapositive gives
(6), with all previous premises retained. QED.

## 4. What this settles and what it leaves

The fixed-pattern isometry shows that every finite switch pattern occurs
somewhere in the progression. Equations (1)--(6) add a quantitative
restriction when the pattern length is tied to its **own** residual
parameter. In particular, no fixed number of constant-switch runs can
describe an actual slot prefix of linear length in `L` for arbitrarily
large `r`.

This restricts descriptions; it does not exclude all long slot prefixes.
An arbitrary binary switch sequence can have an unbounded number of
runs and satisfy these bounds. The independent
[long-switch endpoint theorem](LONG_SWITCH_EXCLUSION.md) supplies the
critical-central-band transfer for sufficiently many initial slots.
Neither result covers every possible actual valuation word after the
certified prefix, and leaving the two-slot language is not descent.

The general cumulative repetition restriction is prior work in the
repository. The contribution of this note is its exact application to the
new decoder coordinate, with the 52-step preceding-prefix cost, the
nonvanishing check, and a stated effective threshold. No new application
of an external theorem, source-independent reset estimate, or universal
coverage claim is made.
