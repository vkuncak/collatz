# Rational reformulations and finite proof progress

Date: 6 December 2026. Baseline commit:
`81238f7aa16df516d59e3ba9b572fc840c5093a7`.

## Result and scope

There is an exact rational reformulation of Collatz, including one that
requires only ordinary fractions and an independently terminating recursion.
The remaining assertion becomes an image-coverage theorem for that recursion.
This is a constructive presentation of the classical Bernstein conjugacy
formulation, not a proof of its unresolved coverage assertion.

This continuation proves and checks several supporting facts: a natural rank
for clearing powers of three from positive rational denominators; a general
rational-center first-descent dichotomy; exact transitions out of the three
exceptional negative-center patterns; a sixth-power necessary inequality for
integer prefixes without descent or repeated odd states; and an obstruction
to finite residue-dependent rational ranking formulas.

All new work is confined to this component. The earlier research and its
verification records remain unchanged. These are mathematical proofs with
exact arithmetic checks, not new Lean declarations or a universal Collatz
proof. No literature-priority claim is made.

## 1. A total recursion on ordinary rational numbers

Let `D={b in N: b>0 and 3 does not divide b}`. For `b>1` in this set define

\[
 H(b)=\begin{cases}
 b/2,&b\text{ even},\\
 (b+3)/2,&b\text{ odd}.
 \end{cases}
\]

It stays in `D` and strictly decreases. In the odd case, `b>=5`, so
`(b+3)/2<b`; in the even case the assertion is immediate. Hence the following
recursion is independently total:

\[
 \boxed{
 G(1)=1,\qquad
 G(b)=\begin{cases}
 2G(b/2),&b\text{ even},\\[2pt]
 \bigl(2G((b+3)/2)-1\bigr)/3,&b>1\text{ odd}.
 \end{cases}}
 \tag{1}
\]

Every value is in `Z[1/3]`: a rational whose reduced denominator is a power
of three. Examples are

| `b` | `G(b)` |
|---:|---:|
| 1 | 1 |
| 2 | 2 |
| 5 | 7/3 |
| 7 | 11/9 |
| 11 | 13/27 |
| 13 | 5 |
| 19 | -1/81 |
| 23 | 3 |
| 1595 | 7 |

Some outputs are negative or nonintegral. No claim that all outputs are
positive integers is intended.

Extend the shortcut map `C` to rational numbers with odd denominator by
using numerator parity. Formula (1) gives exact, automatically guarded
inverse steps: `2x` is even, while `(2x-1)/3` is odd when `x` has odd
denominator. Therefore, for every `b>1` in `D`,

\[
 C(G(b))=G(H(b)).
 \tag{2}
\]

Following the strictly decreasing `H` argument ends at `G(1)=1`. Thus
every `G(b)` has a finite rational Collatz trajectory to one. In particular,
every positive integer in the image is proved convergent.

Conversely, suppose a positive integer `n` first reaches one at time `t`.
Let `epsilon_j` be the parity at time `j<t`, and set

\[
 P=\sum_{j=0}^{t-1}\epsilon_j2^j,
 \qquad b=2^t-3P.
 \tag{3}
\]

Then `b` is a positive integer not divisible by three. For `t>=2`, the
last two states before first reaching one are four and two, so the last
two bits of `P` are zero and `P<2^(t-2)`. Cases `t=0,1` give `b=1,2`.
The suffix versions of (3) evolve under `H` and have exactly the same
parities as the integer trajectory. Reversing these finite steps using
(1) gives `G(b)=n`.

Consequently the exact reformulation is

\[
 \boxed{\text{Collatz}\quad\Longleftrightarrow\quad
 \mathbb N_{>0}\subseteq G(D).}
 \tag{4}
\]

The construction of `G` is total without assuming (4). Its coverage of
every positive integer is the unresolved obligation. This mirrors the
existing report's distinction between total certificate construction and
universal successful coverage.

## 2. Relation to the classical two-adic conjugacy

Write `Z_2` for the two-adic integers. An infinite binary series is
interpreted through its residues modulo every power of two. It is not
being summed in the ordinary real metric.

Define the parity encoding

\[
 Q(x)=\sum_{j\ge0}\bigl(C^j(x)\bmod2\bigr)2^j
\]

and the binary shift `S(q)=(q-(q mod2))/2`. Then

\[
 Q(C(x))=S(Q(x)).
 \tag{5}
\]

The map `Q` is a bijection of `Z_2`; its inverse is the classical map
`Phi`. If the one-bit positions of a code are `d_0<d_1<...`, then

\[
 \Phi\left(\sum_i2^{d_i}\right)
 =-\sum_i\frac{2^{d_i}}{3^{i+1}}
 \tag{6}
\]

in the two-adic sense. For example,

\[
 Q(1)=1+4+16+\cdots=-\frac13,
 \qquad Q(2)=-\frac23,
 \qquad Q(3)=-\frac{23}{3}.
\]

The ordinary rational recursion above is exactly

\[
 G(b)=\Phi(-b/3).
\]

For a positive integer `n`, one has the classical equivalence

\[
 \boxed{C^t(n)=1\text{ for some }t
 \quad\Longleftrightarrow\quad 3Q(n)\in\mathbb Z,}
 \tag{7}
\]

where `Z` means ordinary integers, not merely two-adic integers. Indeed,
for a rational code `q=a/3`, the shift updates its integer numerator by
`a -> a/2` if even and `a -> (a-3)/2` if odd. Outside `{-3,-2,-1,0}` this
strictly approaches that finite set. The corresponding orbit states under
`Phi` are `{-1,2,1,0}`. A positive integer orbit excludes zero and minus
one, leaving the usual cycle. The forward implication follows from (3).

On the positive convergent basin, `R(n)=-3Q(n)` is a positive natural
rank, with

\[
 R(C(n))=\begin{cases}R(n)/2,&n\text{ even},\\
 (R(n)+3)/2,&n\text{ odd}.
 \end{cases}
\]

It strictly decreases for `n>1`. Proving that this is an ordinary positive
integer for every positive integer input is exactly the difficult membership
claim, not a consequence of the simple displayed recurrence.

The distinction from mere rationality is crucial. A rational `Q(n)` has an
eventually periodic binary expansion and therefore yields an eventually
periodic Collatz orbit. It need not select the trivial cycle. The general
Periodicity Conjecture asserts rationality of `Q(x)` for every
odd-denominator rational `x`; this is not assumed here.

These conjugacy formulas and the denominator-three formulation are classical:
[Bernstein (1994)](https://cr.yp.to/papers/231.pdf),
[Bernstein and Lagarias (1996)](https://websites.umich.edu/~lagarias/doc/bernstein.pdf).
See [conjugacy/NOTE.md](conjugacy/NOTE.md) for full proofs and constructive
finite encodings.

## 3. Which rational domain is equivalent to the integer problem?

The rational extension uses the ring `Z_(2)` of fractions with odd
denominator. For a reduced fraction `p/q`, with `q>0` odd, an even step
preserves the reduced denominator. An odd step also preserves it if
`3` does not divide `q`; otherwise it removes exactly one factor of three.
This follows from

\[
 \gcd(3p+q,q)=\gcd(3p,q)=\gcd(3,q).
\]

Thus denominators coprime to six are invariant, and there are positive
noninteger cycles, for example

\[
 \frac15\longrightarrow\frac45\longrightarrow\frac25
 \longrightarrow\frac15.
\]

The assertion that every positive odd-denominator rational reaches one
would be false. The rational-cycle setting and affine formulas are
classical; see [Halbeisen and Hungerbuehler (1997)](https://people.math.ethz.ch/~halorenz/publications/pdf/collatz.pdf).

For the smaller domain `Z[1/3]`, however, there is an unconditional
denominator-clearing proof. Represent a positive rational by `a/3^m`,
with `a>0,m>0`, and use the natural rank

\[
 W(a,m)=a+3^m.
\]

If `a` is even, replace `(a,m)` by `(a/2,m)`, decreasing `W` by `a/2`.
If `a` is odd, replace it by

\[
 \left(\frac{a+3^{m-1}}2,m-1\right),
\]

and the new rank is exactly `W/2`. Both transitions are the actual rational
Collatz step. Consequently a positive integer is reached in finitely many
steps. The rank applies until `m=0`; it supplies no decreasing integer rank
after that boundary.

It follows that Collatz is equivalently the assertion that **every positive
rational whose denominator is a power of three reaches one**. This equivalence
has a finite, independently terminating reduction from the rational input
to an integer input.

## 4. Every finite parity pattern has arbitrarily large convergent lifts

Let a prescribed word have length `k`, `s` odd steps, and affine map

\[
 F_w(n)=\frac{3^s n+B}{2^k}.
\]

If `s>0`, then `3` does not divide `B`. The integer two generates all units
modulo `3^s`; its order is `2*3^(s-1)`. Hence there are arbitrarily large
integers `h` such that

\[
 2^{k+h}\equiv B\pmod{3^s}.
\]

For such `h`, define

\[
 n_h=\frac{2^{k+h}-B}{3^s}.
 \tag{8}
\]

Choose `h` large enough that `n_h>2^k`. The affine parity-cylinder condition
then proves that `n_h` follows the prescribed word, reaches `2^h`, and
reaches one after `h` further even steps. No earlier hit of one occurs in
the prescribed prefix because each shortcut step is at least half its input.
The all-even word is handled directly by a power of two.

Thus any finite parity cylinder contains arbitrarily large explicitly
convergent integers, including above any empirical verification bound.
This does not prove that every integer in that cylinder converges. It does
show why a finite expanding prefix alone cannot witness divergence.

For the word `1^k`, a particularly simple choice is

\[
 h\equiv3^{k-1}\pmod{2\cdot3^{k-1}},\qquad
 n=\frac{2^k(2^h+1)}{3^k}-1.
\]

The common-prefix construction and primitive-root justification are given
in [conjugacy/NOTE.md](conjugacy/NOTE.md).

## 5. Rational centers give a general first-descent dichotomy

For an odd-denominator rational center `x`, an integer lift `n` shares
exactly `v_2(n-x)` parity choices with it. Along any shared length-`k`
prefix with `s_k` odd steps,

\[
 C^k(n)-C^k(x)=\frac{3^{s_k}}{2^k}(n-x).
 \tag{9}
\]

Let `kappa(x)` be the first positive `k` with `3^(s_k)<2^k`, or infinity
if no such prefix exists. If `kappa(x)=k` is finite, then every sufficiently
large lift sharing that prefix has **first descent exactly at time k**:
its exact cutoff is `n>B_k/(2^k-3^(s_k))`, while every earlier prefix has
multiplier at least one and nonnegative offset.

Therefore, if integer starts grow to infinity ordinarily and converge
two-adically to `x`, their first-descent times are eventually the constant
`kappa(x)` when this is finite, and tend to infinity when it is infinite.
The latter conclusion allows finite but unbounded descent times.

Given a verified eventual-cycle witness for `x`, this dichotomy is decidable
by finite arithmetic. A positive or zero eventual cycle has multiplier
less than one, so sufficiently many traversals overcome any preperiod
expansion. A negative cycle has multiplier greater than one, so testing
the cumulative prefixes through the preperiod and first traversal suffices.
No assertion that all rational centers have eventual-cycle witnesses is used.

This unifies the previous motif and defect searches. In particular,
`2^L-c` approaches `-c` two-adically while growing to positive infinity
ordinarily. Its long negative-cycle shadow is not a positive infinite
integer limit.

There are also exact transition formulas beyond the forced prefix. For
`2^(3t)-5`, the exit followed by two even steps is

\[
 Z_t=\frac{9^t-5}{4}.
\]

For even `t`, `v_2(Z_t+1)=1+v_2(t)`, specifying a shadow of center minus
one. For odd `t>1`, `v_2(Z_t-1)=1+v_2(t-1)`, specifying a shadow of center
one. The exceptional case `t=1` reaches one. These are uniform arithmetic
transition rules. The checkpoint is below the original `2^(3t)-5` exactly
for `1<=t<=11`, so local contraction after the switch does not settle all
original inputs.

The reset family is centered at `-13/9`:

\[
 -13/9\longrightarrow-5/3\longrightarrow-2\longrightarrow-1.
\]

Its cumulative prefixes never contract. Although the local `10` prefix
from `-5/3` has multiplier `3/4`, composing it with the first step from
the original center gives `110`, with multiplier `9/8`. This explains
precisely why the retained original target cannot be discarded when
changing centers. Full proofs are in [centers/NOTE.md](centers/NOTE.md).

## 6. Rational coordinates for the retained target

For an actual prefix from a positive integer `N`, put

\[
 \rho_k=\frac{2^k}{3^{s_k}},\qquad z_k=\frac{B_k}{3^{s_k}}.
\]

Then

\[
 C^k(N)=\frac{N+z_k}{\rho_k},\qquad
 C^k(N)<N\ \Longleftrightarrow\ \rho_k>1+\frac{z_k}{N}.
 \tag{10}
\]

The exact recurrences start at `(rho,z)=(1,0)`:

\[
 \begin{array}{c|cc}
 &\rho'&z'\\\hline
 \text{even}&2\rho&z\\
 \text{odd}&2\rho/3&z+\rho/3.
 \end{array}
\]

This is a rational inequality against the retained original input. It
preserves the additive term that a multiplier-only argument omits.

There is a further integer restriction. Suppose `N>1` is odd and a
nonempty actual length-`k` prefix stays at least `N`, and its `s` odd
input states are pairwise distinct. Sorting those states gives lower
bounds `N,N+2,...,N+2s-2`.
Multiplying the actual step ratios therefore gives

\[
 \frac{2^k}{3^s}
 \le\prod_{j=0}^{s-1}\left(1+\frac1{3(N+2j)}\right).
\]

For every real `x>1`,

\[
 \left(1+\frac1{3x}\right)^6<\frac{x+1}{x-1},
\]

because the numerator of the positive difference is

\[
 243x^5+675x^4+405x^3+117x^2+17x+1.
\]

The product telescopes, proving the exact necessary inequality

\[
 \boxed{(N-1)2^{6k}<(N+2s-1)3^{6s}.}
 \tag{11}
\]

A least aperiodic counterexample would satisfy this at every nonempty
prefix. If it fails, the assumptions of no descent and no repeated odd
state cannot both hold. It is also applicable to one primitive cycle
based at its least element. This is a necessary condition; expanding
parity words readily satisfy it, so no universal descent follows.

For example, an actual prefix with 485 shortcut steps and 306 odd steps
from an odd original target `N>=99,477` must already have descended or
repeated an odd input state. The exact inequality permits at most
`N=99,475` when those odd states are distinct and descent has not occurred.

Proof details, rational composition, and exact checks are in
[rational_dynamics/REPORT.md](rational_dynamics/REPORT.md).

## 7. A restriction on rational ranking formulas

A scalar rational function of the current integer alone cannot strictly
decrease on every nonterminal shortcut step. The same remains true if
one chooses a different rational formula for each residue modulo a fixed
integer, or uses a fixed finite lexicographic tuple of such formulas.

The constructive proof supplies arbitrarily large expanding pairs and
contracting finite paths whose endpoints lie in the same residue class.
A nonconstant rational function is strictly monotone beyond its finitely
many poles and derivative zeros. Expanding pairs force one direction of
monotonicity; contracting paths force the opposite. A constant formula
cannot strictly decrease. For a lexicographic tuple, apply the argument
to its first nonconstant component on that residue class.

This rules out that specified language of current-state ranks. It does
not rule out ranks using a retained original target, unbounded history,
unbounded digit information, or other nonrational features. It also does
not contradict `R(n)=-3Q(n)`: that map is not shown to be a finite
residue-dependent rational function of `n`.

See [rational_dynamics/REPORT.md](rational_dynamics/REPORT.md) for the explicit
same-residue construction and its extension to the odd accelerated map.

A decreasing rational quantity alone would also be insufficient because
the ordinary order on positive rationals is not well-founded. For example,
the history-dependent potential `V=1/(rho+2z)` strictly decreases on every
binary parity word: its denominator increases by `rho` at an even step
and by `rho/3` at an odd step. For the infinite all-one word it decreases
to `1/2`. The remaining requirement is a well-founded range or a proved
crossing of (10), with integer admissibility retained.

## 8. The remaining proof obligation

The ordinary-rational statement (4) gives a total object whose coverage can
be studied without assuming Collatz. The center transfer theorem explains
which infinite families already have bounded certificates and which
require input-dependent transitions. Equations (10) and (11) retain the
original-target and integer-spacing constraints through those transitions.

What is still missing is a theorem forcing every positive integer into
the image of `G`, or equivalently forcing the rational trajectory for
every original integer target `N>1` to cross the retained-target
inequality, with one already terminal. Establishing local
contraction, rational periodicity of selected centers, or a finite list of
center transitions does not by itself prove that assertion. The new rank
for clearing denominators ends exactly at the integer boundary, where
the original problem resumes.

## Reproduction

From the repository root, using Python's standard library only:

```sh
python collatz_ordinal/rational_bridge/conjugacy/check_conjugacy.py
python collatz_ordinal/rational_bridge/centers/check_centers.py
python collatz_ordinal/rational_bridge/rational_dynamics/check_rational_dynamics.py
python collatz_ordinal/rational_bridge/verify_independent.py
```

The last checker imports no component code. Its independent checks include
5,462 arguments of the total rational recursion; 1,024 reconstructed integer
images; 6,494 reduced-denominator steps; 4,474 denominator-rank transitions;
4,094 rational period words; 2,644 no-descent prefixes for (11); and 136
replays of same-residue obstruction witnesses. These are finite validation
counts, not new universal theorems or a contiguous Collatz verification bound.
The exact result is in [independent_verification.json](independent_verification.json).
