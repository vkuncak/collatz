# Rational height, factor complexity, and structured parity words

## Established results and scope

This note proves a rational-approximation obstruction using the exact
height of an eventually periodic parity word. It has three consequences:

1. An infinite parity word that is not eventually periodic and has a
   rational 2-adic seed must have factor-complexity slope at least
   `log(2)/log(3/2)`. In particular every Sturmian parity word has an
   irrational seed.
2. A low-complexity condition on the first `8L_r` actual residual tail
   bits forces descent by time `5L_r+6`. This is conditional on the
   actual prefix having that complexity; it is not a uniform descent proof.
3. The binary Thue–Morse coding has a rational seed exactly when its
   two nonempty code words commute. This completes the classification
   using the unrestricted Padé theorem in the adjacent component.

All claims below have ordinary proofs. The checker supplies exact finite
controls, not substitutes for the arguments. Here **aperiodic** means
**not eventually periodic**. The literature audit in `SOURCES.md` records
overlapping public work; no novelty or transcendence claim is made.

## 1. Exact rational approximants from periodic tails

For a binary word `W` of length `ell`, with `s` ones, write

\[
F_W(x)=\frac{3^s x+\beta_W}{2^\ell}.
\]

Induction on the appended bit gives

\[
0\le\beta_W\le3^\ell-2^\ell.
\tag{1}
\]

If `U` has length `u` and `a` ones, and `V` is nonempty of length
`p` with `s` ones, the seed of `UV^infinity` is

\[
\eta_{U,V}=\frac ZD,\quad
D=3^a(2^p-3^s),\quad
Z=2^u\beta_V-\beta_U(2^p-3^s).
\tag{2}
\]

The denominator is odd and nonzero. The fixed point
`beta_V/(2^p-3^s)` lies in the finite parity cylinder for `V`, so its
itinerary is exactly `V^infinity`. Pulling it back through `U` gives
(2), including its initial parity guards. Equivalently one can use
the uniqueness of the nested 2-adic cylinders.

**Height lemma.** The unreduced integers in (2) satisfy

\[
\boxed{\max(|Z|,|D|)<3^{u+p}.}
\tag{3}
\]

**Proof.** Put `d=2^p-3^s`. If `d>=0`, `Z` is a difference of
two nonnegative terms, each smaller than `3^(u+p)`. If `d<0`,

\[
Z=2^u\beta_V+\beta_U(3^s-2^p)
\le(2^u+\beta_U)(3^p-2^p)
\le3^u(3^p-2^p)<3^{u+p}.
\]

Also `|D|<3^(a+p)<=3^(u+p)`. `square`

**Rational agreement criterion.** Let `x=A/B` with `B>0` odd,
and put `K=|A|+B`. If its actual parity word agrees with
`UV^infinity` for `q` bits, then either `x=eta_(U,V)` or

\[
\boxed{2^q<K3^{u+p}.}
\tag{4}
\]

Indeed `AD-BZ` is an integer divisible by `2^q`, because parity
agreement is exactly 2-adic agreement. If nonzero its absolute value
is at least `2^q`, whereas (3) bounds it strictly above by
`K3^(u+p)`.

Consequently, an aperiodic word with approximating prefixes
`UV^infinity` for which `q-(u+p)log_2(3)` is unbounded has an
irrational seed. This uses rational heights alone; an algebraic
irrationality or transcendence theorem is not needed.

## 2. Factor complexity and every Sturmian word

Let `p_w(n)` count the distinct length-`n` factors of an infinite
word `w`.

**Factor-complexity theorem.** If `w` is aperiodic and its seed is
`A/B` as above, then for every `n>=1`,

\[
\boxed{p_w(n)>
\frac{n-\log_2(|A|+B)}{\log_2(3/2)}.}
\tag{5}
\]

In particular

\[
\liminf_{n\to\infty}\frac{p_w(n)}n
\ge\frac{\log2}{\log(3/2)}\approx1.709511.
\tag{6}
\]

**Proof.** Among the factors beginning at `0,...,p_w(n)`, two
are equal, at positions `i<j<=p_w(n)`. Put `U=w[0:i]` and
`V=w[i:j]`. The equality of factors shows that `w` agrees with
`UV^infinity` through position `j+n-1`, even when the factors
overlap. The seeds are unequal because `w` is not eventually
periodic. Thus (4) gives

\[
2^{j+n}<(|A|+B)3^j,
\]

and rearrangement proves (5). `square`

**Sturmian corollary.** Every Sturmian parity word has an irrational
2-adic seed, since it is aperiodic and `p_w(n)=n+1`.

For completeness the conclusion applies directly, without any
classification theorem, to every lower or upper mechanical word of
irrational slope `0<alpha<1` and arbitrary intercept `rho`:

\[
w_j=\lfloor(j+1)\alpha+\rho\rfloor
       -\lfloor j\alpha+\rho\rfloor.
\tag{7}
\]

Its limiting frequency of ones is `alpha`, so it is not eventually
periodic. A length-`n` factor is determined by the phase
`{j alpha+rho}`. The `n` thresholds `{-k alpha}`, `1<=k<=n`,
divide `[0,1)` into at most `n+1` intervals, each giving one factor.
The floor convention assigns boundary points to one adjacent
interval; the ceiling convention reverses that choice. Hence
`p_w(n)<=n+1`, contradicting (5) for large `n` under rationality.

Finite prefixes, finite shifts, and finitely many bit changes
preserve these irrationality conclusions. The seeds before and after
any fixed prefix are related by an affine map of nonzero rational
slope; the same is true for two prefixes followed by a common tail.

## 3. A finite low-complexity condition that forces descent

Retain the residual definitions

\[
L=L_r=2\cdot3^r+1,\quad N_r=2^L-1,\quad
H_r=(3^{L+2}+c_r)/64,
\quad c_r\in\{13,29\}.
\]

The checkpoint `H_r` is reached after `L+6` shortcut steps. The
following condition concerns its **actual** tail, not an independently
chosen symbolic word.

**Finite-complexity descent theorem.** If the first `8L` actual
tail bits contain at most `4L` distinct factors of length `4L-1`,
then `N_r` descends below itself by time `5L+6`.

**Proof.** Put `n=4L-1`. The `4L+1` factors beginning at
`0,...,4L` all lie in the stated prefix, so two agree at `i<j<=4L`.
They give a periodic-tail approximation as in Section 2 with
`u+p=j` and agreement `j+n`. For `L>=7`,

\[
H_r+1<3^{L+2}/32,
\]

and

\[
(H_r+1)(3/2)^{4L}
<\frac{3^{5L+2}}{2^{4L+5}}<2^{4L-1},
\tag{8}
\]

where the last inequality follows from `3^5<2^8` and `9<16`.
It follows that `2^(j+n)>(H_r+1)3^j`. Criterion (4) therefore
forces **equality** `H_r=eta_(U,V)`: the actual trajectory reaches
a positive cycle by tail time `i`, with period `j-i<=4L`.

For `r>=4`, the existing first-coefficient-crossing theorem gives

\[
N_r>\frac{2^{14}}3(4L)^{15}.
\tag{9}
\]

The stored proof starts at `L=163` and propagates the inequality;
it applies to every positive start, including a cycle minimum.
If that minimum `M` were at least `N_r`, its cycle multiplier
would be less than one (the positive offset in the cycle identity
forces this). A first coefficient crossing occurs within the cycle
with at most `4L` odd steps. The existing theorem and (9) would
then force a state strictly below `M`, contradicting minimality.
Thus `M<N_r`. It occurs by tail time `j<=4L`, so descent occurs
by original time `L+6+4L`. The three cases `r=1,2,3` already
have exact descents within this same budget. `square`

A prefix of any lower or upper mechanical word has at most `n+1`
length-`n` factors, including a rational slope. Therefore the
theorem applies whenever the first `8L` actual tail bits are such
a prefix. It also applies to many other finite words satisfying
the displayed complexity bound.

This is a sufficient condition. No argument here shows that the
actual residual tails all have low complexity. The theorem is not
a newly established positive infinite subfamily of residual indices.

## 4. Complete rationality classification for binary Thue–Morse codes

Let `U,V` be nonempty binary words and code the Thue–Morse control
by `0 -> U`, `1 -> V`. Put `p=|U|+|V|`, `s=|U|_1+|V|_1`,
and let `beta_0,beta_1` be the offsets of `UV,VU`.

**Classification theorem.** The following conditions are equivalent:

1. The coded word has a rational 2-adic seed.
2. `UV=VU`.
3. `U,V` are positive powers of a common nonempty word.
4. The coded word is periodic.
5. The coded word is eventually periodic.

**Proof.** Since `UV,VU` have the same length and odd count,
equality of their offsets gives the same residue modulo `2^p`.
Uniqueness of the finite parity word of a residue implies

\[
\beta_0=\beta_1\quad\Longleftrightarrow\quad UV=VU.
\tag{10}
\]

If the words do not commute, the cancelled Padé theorem in
`../pade/RESULTS.md` proves that their coded seed is irrational,
with no density restriction. Thus 1 implies 2. The standard
commutation statement 2 implies 3 has a short induction: if
`|U|<=|V|`, the identity forces `V=UT`; cancellation gives
`UT=TU`, and induction on the sum of lengths concludes, with
the empty `T` case immediate. Condition 3 makes every
concatenation the same common word repeated forever, giving 4.
The implication 4 to 5 is immediate, and (2) shows that 5 gives
a rational seed. `square`

The irrational case remains irrational after arbitrary finite
prefixes, shifts, or finite modifications. This classification is
specific to a binary Thue–Morse control: it is not a rationality
classification for all automatic or all morphic parity words.

## 5. Validation and dependencies

Run `python3 collatz_ordinal/rational_tail_progress/structure/verify_structure.py`
from the repository root. The checker uses exact integers and fractions
only. It checks finite prefix/period heights and their actual rational
parities, the commutation criterion, the repeated-factor approximation
including equality cases, exact quadratic mechanical words, and the
inequalities and stored small descents used by the finite theorem.

The only prior research inputs are the parity-cylinder identity, the
existing first-crossing threshold, and the three stored small descents.
The Thue–Morse classification additionally uses the adjacent Padé proof.
The scripts do not test or claim the open uniform odd-excess bound.
