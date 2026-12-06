# A stronger retained-target bound from the missing multiples of three

Date: 6 December 2026. These are ordinary mathematical proofs with exact
finite checks. They strengthen the distinct-state argument while retaining
the original input. They do not prove that the required descent occurs,
exclude all positive cycles, or add Lean declarations. No literature-priority
claim is made.

## 1. The additional integer constraint

Write the shortcut map as

\[
C(n)=\begin{cases}n/2,&n\text{ even},\\(3n+1)/2,&n\text{ odd}.\end{cases}
\]

After the first odd step, every subsequent state is coprime to three:
the odd-step numerator is one modulo three, and division by two preserves
nondivisibility by three. In particular, among the odd input states of an
actual prefix, only the initial state can be divisible by three.

The earlier sixth-power comparison used only that distinct odd states
have spacing at least two. Removing the unavailable multiples of three
gives a comparison product of growth order `s^(1/9)` instead of `s^(1/6)`.
The exact finite product below is always at least as strong as the earlier
comparison product. The convenient closed ninth-power bound is not
uniformly stronger for every small parameter, so both finite tests may
be retained.

## 2. The exact admissible comparison product

Fix an odd original target `N>=5`. Suppose an actual prefix
`N=x_0,...,x_k` has `k>=1`, stays at least `N`, and has `s` pairwise
distinct odd input states among `x_0,...,x_(k-1)`. The endpoint may repeat
an input state. Let `y_0,y_1,...` enumerate the odd integers at least `N`
that are coprime to three, together with the initial `N` if it is a
multiple of three. Explicitly:

\[
\begin{array}{c|l}
N\bmod6&y_i\\\hline
1&N+6\lfloor i/2\rfloor+4(i\bmod2),\\
5&N+6\lfloor i/2\rfloor+2(i\bmod2),\\
3&y_0=N,\quad
y_i=N+2+6\lfloor(i-1)/2\rfloor+2((i-1)\bmod2)\quad(i\ge1).
\end{array}
\]

**Theorem 1 (exact filtered product).** Under these hypotheses,

\[
\rho_k=\frac{2^k}{3^s}
\le Q_s(N):=\prod_{i=0}^{s-1}\left(1+\frac1{3y_i}\right).
\tag{1}
\]

**Proof.** Multiplying the actual step ratios gives

\[
\frac{x_k}{N}
=\frac{3^s}{2^k}
 \prod_{\substack{0\le i<k\\x_i\text{ odd}}}
       \left(1+\frac1{3x_i}\right).
\]

The sorted odd input states are termwise at least the `y_i`, and each
factor decreases with its positive argument. Use `x_k>=N`. Since
`y_i>=N+2i`, this exact product also improves or equals the earlier
unfiltered product at every finite `N,s`. QED.

## 3. A closed ninth-power inequality

Set

\[
r_N=\begin{cases}0,&N\equiv1\pmod6,\\
2,&N\equiv3\pmod6,\\1,&N\equiv5\pmod6,
\end{cases}
\qquad L=N-r_N,\qquad d=2L-3>0.
\]

Inspection of the three enumerations gives `y_i>=L+3i`.

**Lemma 2.** For every real `x>3/2`,

\[
\left(1+\frac1{3x}\right)^9<\frac{2x+3}{2x-3}.
\tag{2}
\]

**Proof.** Clearing positive denominators gives the positive polynomial

\[
\begin{aligned}
&(2x+3)(3x)^9-(2x-3)(3x+1)^9\\
&=19683x^8+113724x^7+122472x^6+71442x^5\\
&\quad+26082x^4+6156x^3+918x^2+79x+3>0.
\end{aligned}
\]

All coefficients can alternatively be obtained directly from the binomial
formula: the coefficient at `x^(9-j)` for `1<=j<=8` is
`3^(8-j)(9 binom(9,j)-2 binom(9,j+1))>0`, and the constant is three. QED.

**Theorem 3 (ninth-power retained-target test).** Under the hypotheses of
Theorem 1,

\[
Q_s(N)^9<\frac{d+6s}{d},\qquad
\boxed{d\,2^{9k}<(d+6s)3^{9s}.}
\tag{3}
\]

**Proof.** Apply (2) to `L+3i` and multiply. Its right sides telescope:

\[
Q_s(N)^9
\le\prod_{i<s}\left(1+\frac1{3(L+3i)}\right)^9
<\prod_{i<s}\frac{2L+6i+3}{2L+6i-3}
=\frac{d+6s}{d}.
\]

Combine with (1). QED.

Thus a prefix violating the boxed inequality must already have descended
below `N` or repeated an odd input state. A repeat without descent
certifies a positive nontrivial cycle; it is an alternative, not a
contradiction supplied by this theorem. As before, one primitive period
at a cycle minimum is allowed because the final endpoint is excluded
from the distinct-input hypothesis.

For `2^k>3^s`, the necessary numerical bound can be written

\[
N<\frac{2r_N+3}{2}
 +\frac{3s\,3^{9s}}{2^{9k}-3^{9s}}.
\tag{4}
\]

For example, a no-descent prefix with 27 shortcut steps and 17 distinct
odd inputs permits at most `N=121,123,125` in residues `1,3,5` modulo six,
respectively. The preceding sixth-power test permitted an odd target as
large as 131. These are restrictions on the stated count pair; neither
test proves that every orbit must realize such a pair.

## 4. A directional constraint on surviving paths

Use the odd accelerated orbit

\[
X_{j+1}=\frac{3X_j+1}{2^{e_j}},\qquad
A_j=\frac{3^j}{2^{e_0+\cdots+e_{j-1}}},\qquad A_0=1,
\]

and put `M_t=max_{0<=j<t} A_j`.

**Theorem 4 (retained-target running maximum).** If the first `t>=2`
odd states are distinct and all at least the odd original target `N>=5`,
then, with `L,d` above and `Y=L+3(t-1)`,

\[
\boxed{dY^9<N^9M_t^9\bigl(d+6(t-1)\bigr).}
\tag{5}
\]

**Proof.** Among the `t` states, the maximum is at least `Y`. Since
`Y>N` for `t>=2`, that maximum occurs at some index `j>=1`. The exact
product identity and the proof of (3) give

\[
X_j^9
<N^9 A_j^9\frac{d+6j}{d}
\le N^9 M_t^9\frac{d+6(t-1)}d.
\]

This implies (5). QED.

Consequently, along a hypothetical aperiodic no-descent orbit,

\[
M_t>
\frac{N-r_N+3(t-1)}N
\left(\frac{d}{d+6(t-1)}\right)^{1/9}.
\tag{6}
\]

The right side grows as a positive constant times `t^(8/9)`. At the same
time, applying (3) at every odd checkpoint gives

\[
A_j>\left(\frac d{d+6j}\right)^{1/9}\quad(j\ge1).
\tag{7}
\]

These are different constraints: (7) is a lower bound at every checkpoint;
(6) forces large upward excursions of the running maximum. They do not
assert monotonicity or a comparable lower bound for every individual
`A_j`. In particular, a surviving aperiodic path cannot remain in a
bounded near-critical multiplier band.

## 5. An explicit global running-maximum bound

The original-target condition can be removed at the price of a weaker
constant.

**Theorem 5.** Let `N>=3` be odd. If the first `t>=2` odd states are
distinct and avoid one, then

\[
\boxed{
5\,3^9(3t-2)^9
\le(3N+1)^9(6t-7)M_t^9.
}
\tag{8}
\]

**Proof.** All postinitial odd states are at least five and coprime to
three. Their sorted values are bounded below by `4,7,10,...`. For `j>=1`,
separate the initial factor and telescope (2) on that grid to get

\[
\left(\prod_{i<j}\left(1+\frac1{3X_i}\right)\right)^9
\le\left(\frac{3N+1}{3N}\right)^9\frac{6j-1}{5}.
\]

The `j=1` case is equality; for `j>=2` the displayed bound is strict.
Hence every `X_j` with `1<=j<t` satisfies

\[
X_j^9\le
M_t^9\frac{(3N+1)^9(6t-7)}{5\,3^9}.
\]

The same upper bound covers `X_0=N`, because `M_t>=1` and
`(6t-7)/5>=1`. At least `t-1` of the states are nonterminal odd integers
coprime to three. The maximum of those is at least
`4+3(t-2)=3t-2`. This proves (8). QED.

In particular, every aperiodic positive odd integer orbit has a running
multiplier maximum of order at least `t^(8/9)`. This is a strengthened
version of the basic `t^(5/6)` bound in the companion band analysis.
For an exact upper-cap test, (8) implies

\[
1280\,3^8t^8<(3N+1)^9 M_t^9\quad(t\ge2).
\tag{9}
\]

Thus if `A_j<=M` throughout the first `T` states and
`1280*3^8*T^8 >= (M*(3N+1))^9`, there must be a repeated odd state or
an arrival at one. This is an independently finite eighth-root cutoff.
The companion band theorem uses a simpler fifth-root cutoff; both are
valid. A repeated positive cycle need not be the known cycle at one.

## 6. What still has to be added

For fixed `N`, the exact filtered comparison product has

\[
\log Q_s(N)=\frac19\log s+O_N(1).
\]

Indeed its terms have `y_i=3i+O_N(1)`; expansion of `log(1+u)` leaves
a summable quadratic error and the harmonic coefficient is `1/9`.
Consequently no smaller growth exponent follows from distinctness,
the original lower target, and exclusion of multiples of three alone.
This does not assert that an actual Collatz path attains that comparison
product.

The bounds sharpen the shape of a possible aperiodic counterexample:
it has increasingly large cumulative expansion records and cannot
contract beyond the lower envelope (7) while retaining its target.
They do not force a downward excursion across the offset-sensitive
descent boundary. To close the proof one must still use more of the
ordered arithmetic dynamics, or reduce the surviving obligations to
smaller inputs by an independently well-founded construction.

## 7. Reproduction

Run `python3 collatz_ordinal/retained_target_progress/offset/check_offset.py`.
The checker reconstructs the polynomial, compares admissible-state lists
with direct enumeration, checks actual no-descent prefixes and actual
distinct accelerated prefixes with exact fractions, and verifies the
stated count-pair bounds and cap alternatives. `receipt.json` records
the executed scope and source hashes. These finite checks supplement
the proofs above; they do not establish universal descent.

Earlier source:
[`rational_dynamics/REPORT.md`](../../rational_bridge/rational_dynamics/REPORT.md).
