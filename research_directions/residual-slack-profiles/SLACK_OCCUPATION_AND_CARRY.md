# Barrier slack, carry occupation, and the remaining source match

## Status and purpose

This component concerns only the first residual-carry task. It proves exact
finite restrictions on a hypothetical guarded residual prefix, a modest
improvement at the last noncrossing total, and formal controls showing why
small offsets do not supply the missing complexity or source premise. It
does **not** prove the growing-horizon residual descent statement.

The baseline is `c4fe56e`. The setup and first-crossing implication are from
`research_directions/residual-carry-lifting/BEATTY_CARRY_PRUNING.md`;
the exact partial-source cylinder is from
`research_directions/source-conditioned-offsets/PARTIAL_SOURCE_CONDITIONING.md`.
The finite periodic-approximation argument below refines the coefficient
bound in the existing rational-word argument in
`research_report/sections/rational_tails.tex`. No literature-priority claim
is made. The root continuation separately retains the full known prefix in
the formal upper maximum; that result is not duplicated here.

## 1. Exact slack coordinates

Retain the residual notation

\[
 L=2\cdot3^r+1,\quad N=2^L-1,\quad
 H=\frac{3^{L+2}+c_r}{64},\quad b=v_2(H),\quad z=H/2^b,
 \quad T_0=L+6+b,
\]

where `r>=4`, and let `1<=n<=3L-2`. For a positive valuation word,
write `S_0=0`, `S_i=a_1+...+a_i`, `s=S_n`,

\[
 U_i=\lfloor(L+i+2)\kappa\rfloor-T_0,\qquad
 D_i=U_i-S_i,\qquad \kappa=\log_2 3.
\]

The full source congruence and original-target survival are retained:

\[
 B_n\equiv2^s-3^nz\pmod{2^{s+1}},\qquad
 \Gamma_0>1,\quad D_i\ge0\quad(1\le i\le n),
\]

where `B_n=sum_{i=0}^{n-1}3^{n-1-i}2^{S_i}` and

\[
 \Gamma_i=\frac{3^{L+i+2}}{2^{T_0+S_i}},\qquad
 F_n=B_n/2^s.
\]

The baseline theorem makes these conditions equivalent to an actual
no-descent prefix in the stated budget. A formal word satisfying only the
slack inequalities is not automatically actual.

Put

\[
 w_i=U_i-U_{i-1}\in\{1,2\},\quad
 \theta_i=\{(L+i+2)\kappa\},\quad f_i=2^{-\theta_i},\quad
 \eta=\Gamma_0^{-1}\in(0,1).
\]

### Lemma 1: motion and occupation identity

Every such word satisfies

\[
 D_i-D_{i-1}=w_i-a_i,\qquad
 D_i\le D_{i-1}+w_i-1,\qquad
 \Gamma_i=2^{D_i+\theta_i},                              \tag{1}
\]

and

\[
 \boxed{\quad
 F_n=\frac{\Gamma_n}{3}
 \left(\eta+\sum_{i=1}^{n-1}f_i2^{-D_i}\right).
 \quad}                                                   \tag{2}
\]

In particular, slack rises by at most one, only at a position with
`w_i=2`; it can fall by a much larger amount. There is no drift assertion
in (1).

**Proof.** The first assertions follow by subtraction. For (2), the
`i`th summand of `F_n` is

\[
 3^{n-1-i}2^{S_i-s}
 =\frac{\Gamma_n}{3}\frac{2^{T_0+S_i}}{3^{L+i+2}}.
\]

For `i=0` the last factor is `eta`; for `i>=1` it is `f_i2^{-D_i}`.
All quantities are exactly rational: implement
`f_i=2^{bitlength(3^{L+i+2})-1}/3^{L+i+2}`. No floating logarithm is
needed.

## 2. A quantitative carry/occupation dichotomy

Let `m=n-1`, and for `n>=2` define

\[
 Z=3F_n/\Gamma_n-\eta,
 \quad A=\sum_{i=1}^{n-1}f_i,
 \quad N_h=\#\{1\le i<n:D_i\le h\},
 \quad W_h=\sum_{D_i\le h}f_i.
\]

Here `h>=0` is an integer strip width, unrelated to source precision.
The exact layer decomposition is

\[
 Z=\sum_{h\ge0}2^{-h-1}W_h.                                \tag{3}
\]

It follows by summing `2^{-D_i}=sum_{h>=D_i}2^{-h-1}`. For any one
level, with `rho=2^{-h-1}`,

\[
 2^{-h}W_h\le Z\le \rho A+(1-\rho)W_h.                    \tag{4}
\]

These inequalities preserve the known rotation weights rather than
replacing every weight by one. Since `1/2<f_i<1`, a convenient integer
version is

\[
 \boxed{\quad
 \max\!\left(0,\left\lfloor
 \frac{Z-m2^{-h-1}}{1-2^{-h-1}}\right\rfloor+1\right)
 \le N_h\le \lceil2^{h+1}Z\rceil-1.
 \quad}                                                   \tag{5}
\]

The strict endpoints in (5) follow from `1/2<f_i<1`. They are valid
also when the lower expression is negative; the maximum with zero is
essential.

For an actual carry `F_n=delta+2J`, `0<delta<2`, formula (5) becomes a
test on that particular integer candidate. In particular,

\[
 N_h<\frac{3\,2^{h+2}(J+1)}{\Gamma_n}
 <3\,2^{h+2}(J+1).                                       \tag{6}
\]

Thus bounded `J` forces only boundedly many visits to every fixed-width
strip. The other `m-N_h` indices split into at most `N_h+1` excursions,
so some interval of consecutive indices with `D_i>h` has length at least

\[
 \left\lceil\frac{m-N_h}{N_h+1}\right\rceil.               \tag{7}
\]

Conversely a large normalized offset forces many near-barrier visits.
For example, if `F_n>=Gamma_n n/12`, then `Z>n/4-1`; applying the
lower side of (5) with `h=3` gives `N_3>n/5-1`.
The general exact bounds (4)–(5), rather than this illustrative
threshold, are the useful interface for an endpoint candidate.

An excursion is an interval of large positive slack and hence large
coefficient relative to the target. It is not a descent. The one-sided
motion in (1) allows a large final downward jump in slack. Neither a
long excursion nor many near-barrier visits has a sign implication for
the actual parity correction without further source arithmetic.

## 3. Near-maximal carry and a sharp binary optimization

At the last noncrossing total `s=U_n`, the terminal slack is zero and the
baseline formal maximum is

\[
 M=\frac{\Gamma_n}{3}(\eta+A).
\]

Let `q` count the interior off-barrier checkpoints, that is,
`q=#{1<=i<n:D_i>0}`. Then

\[
 M-F_n=\frac{\Gamma_n}{3}
       \sum_{i=1}^{n-1}f_i(1-2^{-D_i}),\qquad
 M-F_n>\frac{\Gamma_n q}{12}\quad(q>0).                   \tag{8}
\]

Large carry close to the maximum therefore forces a sparse set of
off-barrier checkpoints. Between these checkpoints the actual valuations
equal the mechanical increments `w_i` exactly.

There is also an exact formal optimization, beyond the coarse constant
in (8). Replace every interior slack by `min(D_i,1)`, retaining `D_0`
and `D_n=0`. This preserves feasibility under (1), preserves the set of
positive-slack positions, and increases `F_n`. Thus the maximum for a
fixed off-barrier count is attained by a binary slack profile.

For a binary profile `e_i`, the loss in the integer numerator is

\[
 B_{\max}-B_n
 =\sum_{i=1}^{n-1}e_i\,3^{n-1-i}2^{U_i-1},               \tag{9}
\]

subject to `e_i<=e_{i-1}+w_i-1`, `e_n=0`, and the stated count.
At the left boundary one may use `e_0=min(U_0,1)`; this gives exactly
the allowed choices for `e_1`. The minimum loss is a finite two-state
dynamic program with count as an additional coordinate. Its transition
adds the displayed integer weight when `e_i=1`.

This is sharp in the formal class. No residue or actual-source property
is created by the clipping operation. If a separate arithmetic argument
forces at least `Q` positive-slack positions, the minimum loss for exactly
`Q` supplies an upper cap: retain the first `Q` positive positions of any
feasible binary profile and set its later positive positions to zero.
That operation is feasible and can only decrease the loss.

## 4. An actual sparse-slack exclusion at the fixed horizon

The sparse-slack case does admit a finite-word argument, provided its
height is estimated using the bounded slack. Applying the generic
`3^{word length}` coefficient bound would lose this conclusion.

### Theorem 2: finite exclusion of very few off-barrier checkpoints

Assume the complete residual source filter, all original-target guards,
`r>=4`, `n<=3L-2`, and `s=U_n`. Fix an integer `Q>=0`. If there is an
integer `m>=1` with

\[
 n\ge(Q+2)m+2Q+2,\qquad 3^m\ge2^{L+3Q+4},                \tag{10}
\]

then the actual word has more than `Q` interior positive-slack
checkpoints.

**Proof.** Suppose there are at most `Q`. The first zero-slack checkpoint
`p>=1` has `p<=Q+1`. At that checkpoint the actual state `x=y_p` is
less than `3N`. Indeed `Gamma_p<2`,

\[
 y_p=\Gamma_p(N+1)(1+c_r/3^{L+2})+F_p,
 \qquad F_p<\Gamma_p(p/4+5/27),
\]

and the elementary inequalities `p<=3L-2`, `L>=163` give the bound.

After `p`, slack starts at zero, rises by at most one, and is positive
at at most `Q` indices. Hence it never exceeds `Q`. Put `K=2^{Q+1}`.
Every subblock of this remaining word has multiplier strictly between
`K^{-1}` and `K`, and its offset for `j` valuations is less than `Kj/3`.

The mechanical word `(w_i)` has at most `m+1` factors of length `m`:
as its intercept varies, its first `m` letters change only at the `m`
rotation cut points. An off-barrier checkpoint changes at most the two
neighboring valuations. Factors of length `m` touching those two
positions have at most `m+1` possible starting positions. The remaining
word therefore has at most

\[
 C=(Q+1)(m+1)
\]

distinct length-`m` valuation factors. The length condition in (10)
leaves at least `C+m` valuations after `p`. Two length-`m` factors
starting at `i<j<=C` agree. Consequently the actual word agrees with
the eventually periodic word having prefix of length `i` and period
of length `j-i` through `j+m` valuations. This includes overlapping
occurrences.

Write `sigma_t` for cumulative divisions from `p`, let `beta_i` be
the prefix numerator, and let the repeated block have division total
`v` and numerator `C_V`. Its eventually periodic seed is `Z_*/D_*`,
where

\[
 D_*=3^i(2^v-3^{j-i}),\qquad
 Z_*=2^{\sigma_i}C_V-\beta_i(2^v-3^{j-i}).
\]

The denominator is odd and nonzero. The bounded multipliers and offsets
give the explicit bounds

\[
 |D_*|<K^2 2^{\sigma_j},\qquad
 |Z_*|<\frac{K^2j}{3}2^{\sigma_j}.                         \tag{11}
\]

Agreement of the valuation code includes the terminal odd bit, so
`2^{sigma_{j+m}+1}` divides `xD_*-Z_*`. Moreover

\[
 2^{\sigma_{j+m}-\sigma_j+1}>3^m2^{-Q}.
\]

If this integer difference were nonzero, (11) would force

\[
 3^m<2^{3Q+2}(x+j/3)<2^{L+3Q+4},
\]

contrary to (10). Here `x<3N`, `j<=n<=3L-2`, and `L<N` were used.
Thus the actual seed equals the eventually periodic seed and the actual
orbit repeats between the two identified checkpoints. Its positive cycle
lies entirely above `N` and has at most `n` odd steps. Start that cycle
at its minimum state `y_min>=N`. Its positive affine offset forces a
contracting full-cycle multiplier, so a first coefficient crossing occurs
within the cycle's at most `n<=3L-2` odd steps. The baseline threshold
gives `tau(K)<2^14 K^15/3<N<=y_min` for this crossing count `K`.
It would therefore descend strictly below `y_min`, contradicting the
definition of the cycle minimum. This is a contradiction. □

### Corollary 3: two off-barrier checkpoints are necessary

At `n=floor(17L/8)`, an actual surviving word with `s=U_n` must have
at least two interior positive-slack checkpoints. Consequently

\[
 F_n<M-\Gamma_n/6,
 \qquad
 J\le\left\lceil\frac{M-\Gamma_n/6-\delta}{2}\right\rceil-1.
                                                               \tag{12}
\]

**Proof.** Take `Q=1` and `m=ceil((L+7)/kappa)`. The exact integer
comparison `3^{12}>2^{19}` gives `kappa>19/12`, and therefore

\[
 3m+4<\frac{36L+385}{19}<\lfloor17L/8\rfloor
 \qquad(L\ge163).
\]

Theorem 2 applies, and (8) gives (12). The exact two-state loss in (9)
can replace the simpler `Gamma_n/6`.

This is a genuine additional source restriction, but it is quantitatively
modest. At `r=4,5,6,7`, the simple cap changes the candidate counts from
`79,231,376,1277` to `79,231,376,1276`. These are counts in upper
carry intervals, not counts of actual surviving words. The actual
trajectories at these finite parameters already descend before the
objective. Condition (10) cannot, at this horizon, force an unbounded
number of off-barrier checkpoints: its cost grows essentially as
`(Q+2)L/kappa`.

This is a uniform bound that uses no additional observed source prefix.
In an instance where the retained actual prefix already contains two
off-barrier positions, that prefix information subsumes the count premise.
The cap is not necessarily an additional improvement over the strongest
prefix-conditioned maximum developed in the root continuation.

### Relation to the earlier finite-word results

The existing rational-tail finite criterion assumes a factor bound on the
first `8L` tail parity bits. The critical prefix at the present objective
has only `b+U_n=(kappa-1)L+kappa n+O(1)` tail bits, asymptotically less
than `4L`, so that criterion is not directly available here. The generic
periodic-seed height bound `3^{word length}` also does not give the
constants in (10); the bounded-slack bound (11) is the relevant refinement.

The audited Paper 173 finite theorem chooses its window multiplier after
the complexity constant. Its stored application provides no explicit
multiplier showing that this fixed window meets the theorem's required
horizon. The older effective all-prefix run bound counts constant parity
runs; a mechanical valuation word with increments one and two already has
many such runs, so that bound alone does not count nonzero slacks.
These checks identify why the displayed earlier interfaces do not
immediately yield this explicit two-checkpoint statement. They do not
claim that no other prior result can strengthen it. This is a refinement
of the existing finite periodic-approximation argument, not a new general
complexity theorem or a literature-priority claim.

## 5. Many source-conditioned formal words have small offset

The converse use of word complexity fails without additional arithmetic.
The following family keeps the prescribed residual source, a substantial
initial source cylinder, every formal height guard, a fixed suffix, and
the last noncrossing total.

Let `2<=n<=3L-2`, `s=U_n`, `d=ceil(log_2 n)`, and choose a source precision
`h>=1` satisfying

\[
 h+d\le U_0.                                               \tag{13}
\]

Let `p` be the last fully visible actual odd checkpoint, so its cumulative
divisions satisfy `S_p<h` and the next actual valuation is at least
`h-S_p`. Retain that actual prefix. For `p<i<n`, first set

\[
 S_i=U_i-d,\qquad S_n=U_n.                                 \tag{14}
\]

This is a feasible positive composition: its first new cumulative total
is at least `h`, its interior increments are `w_i`, and its final
valuation is `w_n+d`. The known prefix has `D_i>=d`, by (13).
Thus the word belongs to the prescribed source cylinder modulo `2^h`.

Fix `k>=1` terminal valuations and require `p+k+1<=n`, so that the
retained prefix, its first censored transition, and the suffix fit inside
the horizon. Divide the middle into

\[
 M_0=\left\lfloor\frac{n-k-p-1}{3}\right\rfloor
\]

three-transition blocks after checkpoint `p+1` and before the suffix.
Every pair of consecutive barrier increments contains a two, since
`2kappa>3`. In the first two positions of each block choose one index
`i` with `w_i=2`. Independently either keep `D_i=d` or set `D_i=d+1`;
all other interior slacks stay at `d`. A spike changes the corresponding
valuation to one and increases the next valuation by one. Both stay
positive, and the slack is reset by the end of the block.

### Proposition 4: a large formal family below the zero-carry upper band

There are `2^{M_0}` distinct formal words constructed above. They all
have the same total `s=U_n`, the same retained source cylinder, the same
final `k` valuations, and every formal original-target lower-height
guard. Their offsets satisfy

\[
 0<F_n<\frac{\Gamma_n}{3}
       \left(1+\frac{n-1}{2^d}\right)
 <\frac{2\Gamma_n}{3}<\frac43<2.                          \tag{15}
\]

**Proof.** The cumulative construction proves the positivity, barrier,
and partial-source assertions. Every interior slack is at least `d`,
including the fixed prefix. Apply (2), `eta<1`, and `Gamma_n<2`.
The spikes are interior to the middle, so their changes to consecutive
valuations never touch the fixed suffix. □

The precision in (13) can be linear in `L`. For example, if
`r=2 mod4`, then `b=0`: modulo `128`, `3^{L+2}+13=64`. Hence
`U_0=(kappa-1)L+O(1)` on this infinite subfamily, and a fixed positive
fraction of that precision is available while leaving a linear number
of independent spikes.

The words are not asserted to satisfy the full source congruence. Nor
does (15) assert `F_n=delta`: it may not even put the entire band around
the permitted endpoint phase for a given parameter. If one of these
words were actual, its carry would necessarily be zero. These are
controls on relaxed formal tests, not counterexamples to residual
descent or to a sieve applied after exact integrality is already known.

## 6. Small offset does not force low factor complexity

Choose the spike decisions from a binary linear de Bruijn word of order
`t`, of length `2^t+t-1`, whenever this fits among the middle blocks.
The `2^t` different consecutive `t`-bit strings give `2^t` distinct
slack factors of length `3t`, sampled at block boundaries: each bit is
recovered from the presence or absence of a spike in its three positions.

The corresponding mechanical factors have at most `3t+1` types.
At every sampled boundary the slack is exactly `d`. Given a mechanical
factor and a valuation factor, (1) recovers the entire slack factor.
Consequently the number of distinct valuation factors of length `3t`
is at least

\[
 \frac{2^t}{3t+1}.                                        \tag{16}
\]

This also transfers to shortcut parity factors. The slack agrees at the
two ends of a sampled block, so its division total is one of
`floor(3t kappa)` and `ceil(3t kappa)`. A parity factor of length
`ceil(3t kappa)+1`, starting at its first odd input, records all `3t`
valuations and the terminal odd bit. After reserving one additional
middle block for this readout, distinct valuation factors give distinct
parity factors of that common length. Thus the same lower bound applies.

There is therefore no general bounded-linear-complexity conclusion from
the small-offset band, partial source bits, fixed suffix, and formal
guards in Proposition 4. This is a constructive statement about the
displayed class. It does not use a typicality, entropy, or aperiodicity
argument to infer actual drift.

## 7. Saturation of every fixed modulus coprime to six

The parent continuation observed an additional exact use of the independent
spikes. At a selected index `i`, changing `S_i` to `S_i-1` changes the
numerator by

\[
 -g_i=-3^{n-1-i}2^{S_i-1}.                                \tag{17}
\]

Each `g_i` is divisible by `2^h` and `3^k` in this construction, while
it is a unit modulo every fixed integer `M` coprime to six.

### Lemma 5: fixed-modulus saturation

Let `M>=1` be an integer. If at least `M-1` independent spike positions
are available and `gcd(M,6)=1`, the family attains every residue of `B_n` modulo `M`.
The same holds for `F_n` and the formal endpoint `3^n2^{-s}z+F_n`,
since their denominators are invertible modulo `M`. The retained source
cylinder, suffix, its ternary endpoint residue, and (15) stay fixed.

**Proof.** The case `M=1` is immediate. Starting with one attainable residue, adjoining a toggle
replaces the attainable set `A` by `A union (A-g_i)`. A nonempty proper
subset of `Z/MZ` cannot be invariant under translation by the unit
`g_i`: that translation generates the whole cyclic group. Therefore
the set grows by at least one until it is full. After `M-1` toggles it
is full. Divisibility in (17) proves preservation of the other stated
congruences. □

For a fixed finite collection of extra moduli coprime to six, apply the
lemma to their least common multiple. The statement concerns additive
congruences of this numerator or endpoint in this formal family. It
does not cover arbitrary constraints on intermediate states, moduli
growing with the horizon beyond the available spike count, the full
dyadic selector, or the exact carry lattice. In particular it is not a
general impossibility theorem for modular sieves.

## 8. Exact controls and recommendation

The companion driver uses integer powers and rational comparisons only.
The receipt distinguishes formal classes from actual finite orbits.
It checks 3,639 small formal words, 72,780 occupation assertions,
1,485 clipping cases, 170 exact binary dynamic-program maxima, the sparse
slack horizon inequalities, and the spike construction with fixed source
bits and suffixes. Sampled fixed moduli include `5,7,11,35,55,97`.

Actual residual controls show why the small-carry side must be kept:

| `r` | Last tested surviving odd depth | Division total | Carry | Interior zero-slack checkpoints | First odd descent |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 215 | 430 | 0 | 0 | 216 |
| 5 | 660 | 1327 | 0 | 0 | 661 |
| 6 | 2241 | 4400 | 0 | 0 | 2242 |

For `r=5`, only two interior checkpoints have slack at most three,
and there is a length-619 excursion above that strip. All source and
actual-path conditions hold at this finite prefix; the next odd step
descends. This is consistent with, and illustrates, (6)–(7). It is not
an obstruction at the longer fixed objective.

For the spike controls, `(r,h,k)=(4,32,6)` leaves 110 independent
spikes, and `(7,128,8)` leaves 3,069. The selected de Bruijn examples
have respectively 61 distinct length-18 valuation factors and 1,014
distinct length-30 valuation factors. Their parity controls have 61
distinct length-30 factors and 1,015 distinct length-49 factors,
respectively. In these finite examples the
first newly chosen censored valuation differs from the actual one, so
the entire displayed family fails full realization while retaining the
specified partial source bits.

**Recommended use.** Feed the exact occupation bounds (4)–(5), the
one-sided slack transitions, and, when relevant, the sharp binary loss
(9) into a branch whose endpoint/carry and fixed prefix or suffix are
already specified. They are necessary constraints on the missing
prefix and retain ordered information that the single scalar cap loses.
The sparse-slack theorem is a valid extra prune of the very top of the
critical carry window, but its small numerical effect does not justify
treating it as the primary exclusion mechanism.

The concrete remaining lemma would have to show that the prescribed
source cannot realize a slack path whose weighted occupation equals
`3(delta+2J)/Gamma_n-eta` and whose endpoint is the one reconstructed
from the suffix. The low-offset formal family shows that a complexity
or fixed-prime-support premise cannot be supplied merely by the relaxed
conditions already listed. No such complete source-dependent exclusion
is proved here.
