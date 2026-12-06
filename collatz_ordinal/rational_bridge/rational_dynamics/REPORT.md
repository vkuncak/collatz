# A real-rational bridge: parity balance, reciprocal dynamics, and rank barriers

## Main results

The shortcut Collatz problem has an exact formulation using two rational
coordinates, `rho>0` and `z>=0`, and an exact reciprocal Möbius formulation. Keeping
integer admissibility is essential: the natural extension to positive
odd-denominator rationals already has nonintegral cycles above 1.

This note adds two proved statements to that reformulation:

1. **Distinct-odd-checkpoint bound.** If an actual prefix starts at odd
   `N>1`, stays at least `N`, and has `s` distinct odd input checkpoints in
   `k` shortcut steps, then

   \[
   (N-1)2^{6k}<(N+2s-1)3^{6s}.
   \]

   Its contrapositive supplies an exact integer test forcing descent or a
   repeated odd state. The proof gives a sharper rational product first.

2. **Fixed-residue rational-rank obstruction.** No rational function of the
   current integer, even allowing a separate rational formula on every
   residue class modulo a fixed modulus, can strictly decrease on every
   nonterminal Collatz step. The same holds for a finite lexicographic tuple
   of such functions and for the usual odd accelerated map. The proof
   constructs both expanding and contracting paths with arbitrarily large
   endpoints in the same residue class.

These are ordinary mathematical proofs with exact executable checks. They
are not Lean results, universal-coverage results, or literature-priority
claims. The quantitative parity condition that would exclude every
aperiodic counterexample remains unproved.

## 1. Exact normalized affine coordinates

Use the shortcut map

\[
C(n)=\begin{cases}n/2&n\text{ even},\\(3n+1)/2&n\text{ odd}.\end{cases}
\]

Let `W` be a chronological parity word of length `k`, with `s` odd bits.
Its affine expression on its compatible parity class is

\[
C^k(n)=\frac{3^s n+B}{2^k}.
\]

If `d_0<...<d_{s-1}` are the zero-based positions of the odd bits, then

\[
B=\sum_{j=0}^{s-1}2^{d_j}3^{s-1-j}.
\]

Define

\[
\rho=\frac{2^k}{3^s},\qquad
z=\frac{B}{3^s}
 =\sum_{j=0}^{s-1}\frac{2^{d_j}}{3^{j+1}}.
\]

The endpoint becomes the exact real-rational expression

\[
C^k(n)=\frac{n+z}{\rho}.
\]

The initial pair is `(rho,z)=(1,0)`. Appending one parity bit gives

\[
T_0(\rho,z)=(2\rho,z),\qquad
T_1(\rho,z)=\left(\frac{2\rho}{3},z+\frac{\rho}{3}\right).
\]

For concatenated words `PQ`, direct substitution gives the composition law

\[
\rho_{PQ}=\rho_P\rho_Q,\qquad
z_{PQ}=z_P+\rho_Pz_Q.
\]

Thus the rational coordinates preserve the exact affine certificate algebra;
they do not approximate an orbit or discard an offset.

### Original-target descent is an exact half-plane crossing

For a fixed original target `N>1`, a compatible prefix descends precisely
when

\[
\frac{N+z_k}{\rho_k}<N
\quad\Longleftrightarrow\quad
\rho_k>1+\frac{z_k}{N}.
\]

Set `D_k=rho_k-z_k/N`. Then `D_0=1`, and the updates are

\[
D_{k+1}-D_k=
\begin{cases}
\rho_k,&\text{even step},\\
-\dfrac{N+1}{3N}\rho_k,&\text{odd step}.
\end{cases}
\]

First descent is the first strict upcrossing of `D=1`. This is a weighted
rational parity walk. Its weights are themselves multiplied by 2 or by
`2/3`, so an unweighted odd/even count alone does not capture its complete
finite behavior.

The exact rational reformulation of the coverage question is whether an
actual positive integer input can stay forever in

\[
\rho_k\le1+z_k/N.
\]

Here “actual” retains every parity and integer-admissibility constraint:
`(N+z_k)/rho_k` must be the positive integer reached by the prescribed
branches. An orbit trapped in that region never reaches 1. Conversely, a
least nonterminating integer, if one exists, has such a trapped orbit.
The least trapped integer is therefore the least nonterminating integer.
This is an exact reformulation, not a proof that the region must be exited.

## 2. Reciprocal Möbius dynamics and exact cycle divisibility

For `q=1/n`, the two forward branches are

\[
q\longmapsto2q\quad(n\text{ even}),\qquad
q\longmapsto\frac{2q}{3+q}\quad(n\text{ odd}).
\]

The inverse branches are

\[
q\longmapsto\frac q2,\qquad
q\longmapsto\frac{3q}{2-q}.
\]

On the unit-fraction domain, the second inverse branch is allowed only when
`(2n-1)/3` is a positive integer, equivalently `n=2 (mod 3)`. These are
the rational versions of the exact inverse/coalescence conditions used by
the preceding search. Applying the Möbius maps freely to all positive
rationals would enlarge the problem.

The coordinates above give the reciprocal directly:

\[
\frac1{C^k(N)}=\frac{\rho_k}{N+z_k}.
\]

### Word fixed points

A nonempty word with at least one odd bit has a positive fixed point only
when `2^k>3^s`, in which case that point is

\[
\theta_W=\frac{B}{2^k-3^s}=\frac{z}{\rho-1}.
\]

It is a positive integer cycle point exactly when this fraction is a
positive integer. No extra parity guess is needed: integrality of
`(3^s n+B)/2^k` gives the unique parity residue for the whole word.
For completeness, `B mod 2` is the first parity bit. Thus divisibility
by `2^k` first forces the correct initial parity; applying that legitimate
step and inducting forces every remaining bit. A fixed point at least 3
cannot pass through 1 before returning, because continuation from 1 stays
in `{1,2}`.

Dropping integrality creates extra positive rational cycles. For example,
the word `11100` has `3^s=27`, `2^k=32`, and `B=19`, hence fixed point
`19/5`. On the natural odd-denominator rational extension, it follows

\[
\frac{19}{5}\to\frac{31}{5}\to\frac{49}{5}\to
\frac{76}{5}\to\frac{38}{5}\to\frac{19}{5}.
\]

Every value is above 1, but none is an integer. Therefore a theorem about
all positive rational orbits cannot simply be substituted for the integer
Collatz assertion.

## 3. A sixth-root bound from distinct odd checkpoints

### Theorem 1: exact product bound

Let

\[
x_0=N,x_1,\ldots,x_k
\]

be an actual shortcut prefix, with odd `N>1` and `k>=1`. Assume:

- Every `x_i`, including the endpoint `x_k`, is at least `N`.
- The odd input states among `x_0,...,x_{k-1}` are pairwise distinct.

Let `s>=1` be the number of those odd input states. Then

\[
\frac{2^k}{3^s}
\le P_s(N):=
\prod_{j=0}^{s-1}\left(1+\frac1{3(N+2j)}\right),
\]

and

\[
P_s(N)^6<\frac{N+2s-1}{N-1}.
\]

Consequently,

\[
\boxed{(N-1)2^{6k}<(N+2s-1)3^{6s}.}
\]

#### Proof of the exact product bound

Multiplying the actual step ratios gives

\[
\frac{x_k}{N}
=\frac{3^s}{2^k}
  \prod_{\substack{0\le i<k\\x_i\text{ odd}}}
  \left(1+\frac1{3x_i}\right).
\]

The `s` distinct odd input states, sorted in increasing order, are at least
`N,N+2,...,N+2(s-1)`. The displayed factor decreases with its positive
argument. Therefore their product is at most `P_s(N)`. The endpoint
condition `x_k>=N` gives the claimed lower bound on that product relative
to `2^k/3^s`.

#### Finite polynomial proof of the sixth-root bound

For every real `x>1`,

\[
\left(1+\frac1{3x}\right)^6<\frac{x+1}{x-1}.
\]

Clearing the positive denominators reduces this to the following identity
with a positive right-hand side:

\[
\begin{aligned}
&(x+1)(3x)^6-(x-1)(3x+1)^6\\
&\qquad=243x^5+675x^4+405x^3+117x^2+17x+1>0.
\end{aligned}
\]

Apply the inequality at `x=N+2j` and multiply. The right-hand sides
telescope:

\[
P_s(N)^6
<\prod_{j=0}^{s-1}\frac{N+2j+1}{N+2j-1}
=\frac{N+2s-1}{N-1}.
\]

Combining this with the first inequality and multiplying by the positive
denominators gives the boxed integer inequality. No numerical logarithms,
statistical model, or asymptotic approximation is used. QED.

### Precise descent-or-repeat consequence

For any actual prefix from odd `N>1`, if

\[
(N-1)2^{6k}\ge(N+2s-1)3^{6s},
\]

then either some state by time `k` is below `N`, or an odd state repeats
among the input states `x_0,...,x_{k-1}`. In the absence of descent, such a
repeat is above 1 and certifies a nontrivial cycle. This is a finite
alternative; it is not a theorem that the displayed violation must occur.

The endpoint is excluded from the distinct-input-state hypothesis. Hence
the theorem also applies over one primitive period of a nontrivial cycle
started at its minimum: the odd input states in that period are distinct,
and the final return to `N` is allowed.

### Consequence for a least aperiodic counterexample

A least nonterminating start is odd and never descends below itself. If
its orbit is aperiodic, no state can repeat. Thus every prefix satisfies

\[
k\log2-s_k\log3
<\frac16\log\left(\frac{N+2s_k-1}{N-1}\right).
\]

This allows at most logarithmic positive excess of the even-step
contraction over the odd-step expansion. It is consistent with expanding
or sufficiently near-critical parity sequences. It supplies no universal
termination inference on its own.

The exact product has growth exponent `1/6`: for fixed `N`,

\[
\log P_s(N)=\frac16\log s+O_N(1).
\]

Indeed, `log(1+t)=t+O(t^2)`, the squared reciprocal terms have a bounded
sum, and the reciprocal sum over `N,N+2,...` is `(1/2)log s+O_N(1)`.
Therefore an upper bound with a smaller power of `s` cannot hold for the
comparison product merely from distinctness and the lower bound on odd
states. This does not assert that Collatz trajectories attain that worst
case product.

### A useful finite count cutoff

If `2^k>3^s`, the theorem rearranges to

\[
N<1+\frac{2s\,3^{6s}}{2^{6k}-3^{6s}}.
\]

Thus counts alone can exclude a large original target from a no-descent,
distinct-odd-checkpoint prefix. Exact integer examples are:

| Shortcut steps `k` | Odd steps `s` | Largest odd `N` permitted by this necessary bound |
| ---: | ---: | ---: |
| 2 | 1 | 1, so no nonterminal odd target |
| 8 | 5 | 27 |
| 27 | 17 | 131 |
| 65 | 41 | 1,151 |
| 485 | 306 | 99,475 |

For example, a prefix with 485 shortcut steps and 306 distinct odd input
states cannot stay above an odd original target at least 99,477. It must
already have descended or repeated an odd state. This is a theorem about
that count pair, not a claim that all actual orbits must realize it.

## 4. No rank from fixed-residue rational formulas

### Constructive same-residue lemma

Fix any positive modulus `M` and any size bound `X`. There exist arbitrarily
large actual paths with both endpoints `-1 (mod M)` of both kinds:

1. An expanding single shortcut step between odd endpoints.
2. A contracting finite path between odd endpoints.

The same paths give an expanding single step and a contracting finite path
for the odd accelerated map

\[
U(n)=\frac{3n+1}{2^{v_2(3n+1)}}.
\]

#### Construction

Work modulo `Q=2M`, so that the endpoints are odd. Write `Q=2^e q`, with
`e>=1` and `q` odd.

For expansion, take

\[
n_+=2Qt-1,\qquad m_+=3Qt-1.
\]

Both are `-1 (mod Q)`, both are odd, and `C(n_+)=U(n_+)=m_+>n_+`.
Increasing `t` places both above any given bound.

For contraction, set `a=e`. Choose `b>=1` with

\[
2^b\equiv1\pmod q,\qquad 2^{a+b}>3^a.
\]

Such a `b` exists: powers of two are periodic among the finitely many units
modulo odd `q`, and any positive period can be multiplied until the second
inequality holds. For `q=1`, use period one.

Choose arbitrarily large positive `u` satisfying

\[
u\equiv0\pmod q,\qquad
3^a u\equiv1-2^b\pmod{2^{b+e}}.
\]

The second residue is odd and well-defined because `3^a` is invertible
modulo the power of two. The two moduli are coprime, so these conditions
give an infinite arithmetic progression of odd positive `u`.

Put

\[
n_-=2^a u-1,\qquad m_-=\frac{3^a u-1}{2^b}.
\]

The input has exactly `a` initial odd shortcut steps. The following `b`
even steps are valid, and their endpoint is odd because
`m_-=-1 (mod 2^e)`. Thus the actual word is `1^a 0^b` and
`U^a(n_-)=m_-`. The odd-part congruence and `2^b=1 (mod q)` also give
`m_-=-1 (mod q)`. Both endpoints are consequently `-1 (mod Q)`.

Finally,

\[
m_-<n_-
\quad\Longleftrightarrow\quad
(2^{a+b}-3^a)u>2^b-1.
\]

The coefficient is positive. Choosing `u` large ensures this inequality and
puts both endpoints above `X`. This proves the lemma. QED.

### Theorem 2: rational ranking obstruction

Fix `M>=1`. On each residue class modulo `M`, let a proposed scalar rank be
given by a real rational function of the current integer, with a polynomial
numerator and denominator. Such a rank cannot strictly decrease along
every nonterminal shortcut step. Nor can a finite lexicographic tuple of
such rational functions do so. Both statements also hold for `U` on the
odd positive integers.

#### Proof

Consider the formula on the residue class `-1 (mod M)`. A rational function
is eventually constant or eventually strictly monotone: if it is not
constant, its derivative is a nonzero rational function and its polynomial
numerator has a fixed sign beyond its finitely many real roots and poles.

If it is eventually increasing, the arbitrarily large expanding pair in
the lemma contradicts strict rank decrease. If it is eventually decreasing,
the contracting path contradicts strict rank decrease between its two
endpoints. If it is constant, either path gives equal endpoint ranks.

For a finite lexicographic tuple, take the first coordinate that is not
eventually constant on this residue class. Earlier coordinates agree at
both endpoints, so the same eventual-monotonicity argument controls the
lexicographic comparison. If every coordinate is constant, the endpoint
tuples agree. The lemma already supplies odd endpoints and actual `U`
paths, proving the accelerated version as well. QED.

This is a restriction on fixed finite rational formulas of the current
integer. It does not exclude nonalgebraic functions, unbounded valuation
or digit information, history-dependent coordinates, retained targets,
or ranks that decrease only at selected certificate checkpoints.

## 5. Positive rational monotonicity is easy without well-foundedness

There is a complementary observation about the history-dependent
coordinates. Let

\[
H_k=\rho_k+2z_k,\qquad V_k=\frac1{H_k}.
\]

Both are positive. Every parity update, with no integer-admissibility
assumption at all, satisfies

\[
H_{k+1}-H_k=
\begin{cases}\rho_k&\text{bit }0,\\\rho_k/3&\text{bit }1.\end{cases}
\]

Therefore `V_k` strictly decreases at every step of **every** binary word.
This does not prove termination: the usual order on positive rationals is
not well-founded. Along the infinite all-one word,

\[
\rho_k=(2/3)^k,\quad z_k=1-(2/3)^k,\quad
V_k=\frac1{2-(2/3)^k}\downarrow\frac12.
\]

The infinite all-one word is not an actual infinite itinerary of a positive
integer. Its role here is to show that the existence of a strictly decreasing
positive rational potential imposes no coverage constraint. The missing
ingredient is a well-founded value set or a proved condition forcing the
original-target half-plane crossing, with integer admissibility retained.

There is no conflict with Theorem 2. `V_k` depends on accumulated history
`(rho_k,z_k)`, not just a fixed rational formula of the current integer.

## 6. Connection to the guarded certificate framework and remaining lemma

The normalized composition law is precisely compatible with guarded
certificate transport. A phase or supplied source word updates `(rho,z)`
by finite rational arithmetic. The original target remains `N`; descent
continues to mean `rho>1+z/N`, even when an intermediate source has its own
larger entry value. Dropping that original target would change the property
being proved.

Theorem 1 contributes a count-based necessary condition while a target
remains unmet, provided distinct odd checkpoints are retained. Distinctness
is global path information, so this theorem does not follow from a fixed
finite collection of local counters. It also does not bound the number of
phases or resets. Theorem 2 and the positive rational potential explain why
neither a fixed rational formula nor rational monotonicity alone supplies
that missing bound.

A precise sufficient remaining arithmetic lemma for excluding aperiodic
counterexamples is the following: every hypothetical positive integer
trajectory that remains above its odd initial target `N` and never repeats
an odd state must eventually have counts satisfying

\[
(N-1)2^{6k}\ge(N+2s_k-1)3^{6s_k}.
\]

Theorem 1 would then contradict that trajectory's existence. This only
requires a sufficiently large positive excursion of the parity imbalance
past a logarithmic threshold; it does not require a uniform negative drift
at every phase. No proof that every integer-admissible itinerary has such
an excursion is supplied here. Expanding and sufficiently near-critical
itineraries remain compatible with all the proved inequalities. Nontrivial
cycles must also be excluded by a separate argument; the exact rational
fixed-point divisibility condition describes that obligation.

## 7. Exact checks and scope

Run:

```
python collatz_ordinal/rational_bridge/rational_dynamics/check_rational_dynamics.py
```

The checker uses only Python integers and `fractions.Fraction`. It verifies
the full polynomial identity, normalized affine and composition identities,
the offset series, the reciprocal updates, finite rational fixed points,
the nonintegral rational cycle, the telescoping product bound, and the
same-residue path construction. It includes elementary replay of actual
no-descent prefixes and checks the accelerated odd-map witnesses separately.
`verification.json` records the exact scope and examples.

The underlying affine-certificate and retained-target conventions are those
of `research_report/sections/guarded_descent.tex` and
`research_report/sections/hierarchy_ordinals.tex`. The rational-formula
obstruction is different in scope from the finite polynomial-valuation
feature obstruction in `research_report/sections/rewriting_barriers.tex`.
No frozen selector, source catalog, historical receipt, or prior search
artifact is modified by this note.
