# Actual near-target occupation without finite-dictionary coverage

Date: 8 December 2026.

## Result and scope

The occupation criterion in the preceding component requires a new bound
for the **prescribed residual source**. Actualness, an unchanged Mersenne
target, distinctness, and escape from every fixed finite phase dictionary
do not by themselves supply such a bound.

The theorem below constructs many other actual sources in
`[2^L,2^(L+1))` whose first `floor(L/4)` odd transitions stay above the
same target `N=2^L-1`, and whose odd checkpoints all lie in `[N,5N)`.
All those checkpoints are distinct. For any fixed finite dictionary of
phase centers and fixed finite prime set, the sources can be chosen so
that **every checkpoint escapes every center**: each shifted numerator
has a prime factor outside the specified set.

This works for every sufficiently large integer `L`, with an explicit
sufficient cutoff. In particular `L` may be restricted to
`L_r=2*3^r+1`, including the certified progression of residual parameters.
The source is nevertheless different from the prescribed
`z_r=(3^(L_r+2)+13)/128` on that progression. It is not asserted to have
the certified sixteen-valuation prefix, to survive through the full
cut `q`, or to attain the critical total or the central terminal band.
No canonical trajectory from `N` to this substitute source is supplied:
`N` is retained as the comparison target for the actual segment from `x`.

Thus this is an obstruction to an occupation argument based only on the
generic hypotheses just listed. It is **not** a counterexample to the
research contract or to an occupation estimate that uses its full source
and later-survival hypotheses. No new residual descent family is claimed.

## 1. Exact mechanical words and their actual source cylinders

Let `kappa=log_2(3)`. Fix an integer `L>=8`, keep the original target

\[
N=2^L-1,
\]

and choose an integer `h>=1` such that `S_h+1<=L`, where

\[
S_i=\lfloor i\kappa\rfloor\quad(0\le i\le h),\qquad
a_i=S_i-S_{i-1}\in\{1,2\}.
\tag{1}
\]

Since `1<kappa<2`, every valuation is positive and `h<L`. Define the
ordered numerators

\[
B_i=\sum_{j=0}^{i-1}3^{i-1-j}2^{S_j},\qquad B_0=0.
\]

The complete source filter, including the terminal oddness bit, is

\[
3^h x+B_h\equiv2^{S_h}\pmod{2^{S_h+1}}.
\tag{2}
\]

It determines a unique odd residue `R_h mod 2^(S_h+1)`. Precisely the
positive odd integers in this cylinder have actual first `h` valuations
`a_1,...,a_h`. This is the existing exact odd-word source criterion;
equivalently it follows by the usual successive parity lift for a
positive valuation composition.

Let

\[
\mathcal X_{L,h}
=\{x\in\mathbb Z:2^L\le x<2^{L+1},\
 x\equiv R_h\pmod{2^{S_h+1}}\}.
\]

Both interval endpoints are multiples of the modulus. Consequently

\[
\boxed{\quad |\mathcal X_{L,h}|=Q_{L,h}=2^{L-S_h-1}.\quad}
\tag{3}
\]

The actual source varies within this set. The target `N` does not.

## 2. Every candidate has a guarded near-target segment

For `x in X_(L,h)` write its actual odd checkpoints as

\[
y_i=\gamma_i x+F_i,\qquad
\gamma_i=\frac{3^i}{2^{S_i}},\qquad F_i=\frac{B_i}{2^{S_i}}.
\tag{4}
\]

Here `gamma_0=1`, and `1<gamma_i<2` for `i>0`. The strictness follows
because a positive power of three is not a power of two. Also

\[
F_i=\frac{\gamma_i}{3}\sum_{j=0}^{i-1}\frac1{\gamma_j},
\qquad F_0=0,\qquad 0<F_i<\frac{2i}{3}\quad(1\le i\le h).
\tag{5}
\]

The lower endpoint satisfies `y_0=x>N` and `y_i>x>N` for `i>0`.
Since `x<2^(L+1)` and `h<L`,

\[
y_i<2^{L+2}+\frac{2L}{3}<5(2^L-1)=5N
\qquad(0\le i\le h).
\tag{6}
\]

For the last inequality, `2^L>2L/3+5` holds at `L=8` and propagates
to successive integers. Each intervening shortcut run first applies
the odd step and then divides by two until its next odd checkpoint;
its minimum is no smaller than the smaller of the two odd endpoints.
Thus **every intermediate actual shortcut state remains above `N`**,
not only the recorded odd checkpoints.

This proves actual near-target visits and all original-target guards on
the constructed `h`-step segment. It does not assert a guard beyond it.

### A sufficient condition for distinctness

The coefficients `gamma_i` are pairwise distinct. For `i<j<=h`, their
difference has a nonzero integer numerator over `2^(S_j)`, and hence

\[
|\gamma_i-\gamma_j|\ge2^{-S_h}.
\]

If `y_i=y_j`, (4)--(5) would imply

\[
x=\frac{|F_j-F_i|}{|\gamma_i-\gamma_j|}
 <\frac{2h}{3}\,2^{S_h}.
\tag{7}
\]

In particular, all checkpoints are distinct whenever

\[
2^{L-S_h}>2h/3.
\tag{8}
\]

The counting hypothesis in the next theorem implies (8) automatically.

## 3. Exclude all fixed-prime phase coverings by counting

Fix a nonempty finite dictionary `C` of reduced rationals `c=u/d>=1`
with positive odd `u,d`, and a finite prime set `P` containing two.
Use the notation

\[
M=|C|,\quad s=|P|,\quad U=\max_{u/d\in C}u,\quad
c_C=\lceil\log_2(6U)\rceil+1.
\tag{9}
\]

A checkpoint is covered by center `c` over `P` when the positive integer
`Z_c(y)=dy+u` is `P`-smooth. This is exactly the coverage convention of
`phase-dictionary-units/FINITE_CENTER_ESCAPE.md`.

### Theorem. Many actual, distinct, entirely uncovered near-target prefixes

If

\[
\boxed{\quad
Q_{L,h}>M(h+1)(L+c_C)^s,
\quad}                                                    \tag{10}
\]

then at least

\[
Q_{L,h}-M(h+1)(L+c_C)^s>0
\tag{11}
\]

sources `x in X_(L,h)` have the following properties:

1. Their first `h` odd transitions have exactly the valuations (1).
2. All actual shortcut states through those transitions stay above the
   same target `N=2^L-1`.
3. Their `h+1` odd checkpoints are pairwise distinct and belong to
   `[N,5N)`, hence also `[N,17N)`.
4. For every checkpoint `0<=i<=h` and every center `u/d in C`, the
   shifted integer `d*y_i+u` has a prime factor outside `P`.

**Proof.** The first two properties and the interval bound were proved in
sections 1--2. Since `d<=u<=U`, (6) gives

\[
0<d y_i+u<6U\,2^L\le2^{L+c_C-1}.
\]

In a `P`-smooth integer below this bound, the exponent of every prime is
at most `L+c_C-1`. There are therefore at most `(L+c_C)^s` such
integers. This deliberately loose bound uses only that each prime is
at least two.

For fixed `i` and `c`, the map

\[
x\longmapsto d(\gamma_i x+F_i)+u
\]

is strictly increasing, hence injective on the source cylinder. Each
possible smooth value excludes at most one source. Taking the union
over `h+1` checkpoints and `M` centers excludes at most
`M(h+1)(L+c_C)^s` sources. Equations (3) and (10) prove (11).

Finally, (10) gives `Q_(L,h)>h+1`, and so
`2^(L-S_h)=2Q_(L,h)>2(h+1)>2h/3`. This is (8), proving distinctness.
All the shifted integers are positive; not being `P`-smooth therefore
means that each has a prime divisor outside `P`. QED.

The proof does not assume randomness of the source, independence of
successive valuations, or a distribution theorem for primes. It uses
finite source counting and the elementary count of smooth integers.

## 4. An explicit unbounded family and its size

Take

\[
h=\lfloor L/4\rfloor,\qquad D=s+1,\qquad
B=\lceil\log_2 M\rceil+s+1,
\]

and define the integer cutoff

\[
\boxed{\quad
L_0=\max\{c_C,\ 64(s+1)^2,\ 8B\}.
\quad}                                                    \tag{12}
\]

For every integer `L>=L_0`, all conclusions of the theorem hold.
Indeed, `S_h<2h`, so `S_h+1<=2h<=L/2` and

\[
Q_{L,h}\ge2^{L/2}.
\]

Also `L>=c_C` and `h+1<=L+1<=2L` imply

\[
M(h+1)(L+c_C)^s\le M2^{s+1}L^{s+1}.
\]

For real `L>=16`, `log_2 L<=sqrt(L)`. This follows by equality at
16 and positivity of the derivative of `sqrt(L)-log_2 L` thereafter.
The cutoff (12) therefore gives

\[
\begin{aligned}
\log_2\bigl(M2^{s+1}L^{s+1}\bigr)
&\le B+D\log_2 L\\
&\le L/8+L/8=L/4.
\end{aligned}
\]

Thus the number of forbidden sources is at most `2^(L/4)`, whereas the
actual cylinder supplies at least `2^(L/2)` sources. In particular,
there are at least

\[
2^{L/2}-2^{L/4}>0
\]

sources with all the theorem's properties. The cutoff is sufficient
and intentionally conservative; the exact condition (10) can hold much
earlier.

Because `L_r=2*3^r+1` is unbounded, the theorem applies to every
sufficiently large one of these **same Mersenne targets**, and likewise
to targets with `r=4+2^54*j`. For each target the resulting actual
source is selected from `[2^L,2^(L+1))`, rather than assigned the
prescribed nested-power residual form.

### Longer versions of the same counterfamily

The general count is not limited to `h=floor(L/4)`. For `L>=c_C`, put

\[
b_L=B+(s+1)\lceil\log_2 L\rceil+2.
\]

When `L-b_L` is large enough to choose a positive `h` with
`S_h<=L-b_L`, equations (3) and (9) give

\[
Q_{L,h}\ge2^{b_L-1}
 >M(h+1)(L+c_C)^s.
\]

For example `h=floor((L-b_L)/kappa)` works when positive and has

\[
h=L/\kappa-O_{C,P}(\log L).
\]

This strengthens the number of generic near-target visits while keeping
the same actualness, distinctness, and simultaneous escape conclusions.
It still does not reach the original full cut or preserve the prescribed
source. It is not a source-selected residual theorem.

## 5. Why the existing restrictions do not finish the occupation argument

The prior contract needs roughly `0.0200752*m`, or `0.04266*L`, shallow
visits before its cut. Even the simpler family above has more than
`L/4` near-target odd checkpoints. Discarding the first sixteen still
leaves `h-16` such checkpoints at indices `16<i<=h`; for the cutoff
(12), this exceeds the numerical occupation threshold of that contract.
These visits fit before its cut, but the initial sixteen valuations are
different and the construction supplies no assertion about what happens
between its own horizon `h` and the contract's later horizon `q`.
For the uniform numerical comparison, put
`a=180677/9000000` and `b=66073559/3000000`.
The bounds `h-16>=L/4-17` and `m<=17L/8` give
`h-16-(a*m-b)>=(1/4-17*a/8)*L+(b-17)>0`.
Both displayed constants are strictly positive; the cutoff (12) also
ensures `h>16`.

The examples satisfy distinctness and escape **at every checkpoint**
from every fixed dictionary shift. Consequently the finite-dictionary
unit theorem cannot rule them out by strengthening its existing
distinctness assumption or demanding more frequent uncovered states.
The theorem bounds special covered transitions; these paths need have
none of those transitions at all.

The existing single-orbit sparsity estimate counts distinct states in
an interval with a bound of order `N^(39/40)`. A linear number of visits
in `L`, where `N=2^L-1`, is far below that scale. Its reciprocal-product
consequence controls the additive correction once the coefficient
history is known; it does not force that history to cross.

The Yu-based effective repetition and run estimates retain the
prescribed nested-power source and its moving cofactors. Those
source-dependent hypotheses are absent here, so these examples are
not counterexamples to those estimates. Nor does the existing lower
bound on the number of runs directly upper-bound near-target visits.
A useful application must supply that additional implication.

The still-open opportunity is precisely the source dependence: use the
actual `z_r`, its forced earlier prefix, the full horizon and total,
or the exact terminal cell to restrict these generic possibilities.
The counterfamily neither provides that new restriction nor proves it
impossible.

## 6. Verification and sources

`verify_occupation.py` uses exact integers and rational numbers. It checks
small source cylinders exhaustively, their exact candidate counts,
terminal oddness, actual valuations, all guarded checkpoints, the smooth
count bound, and the explicit cutoff calculation. It constructs larger
entirely uncovered examples by dividing shifted values only by the
declared primes; it does not factor the large sources. Its receipt
records the tested dictionaries, prime sets, precise horizons, source
hexadecimal encodings, and proof limitations.

The uniform theorem rests on the proofs above. Finite examples are
controls of the formulas and implementation, not its justification.
No frozen research receipt or Lean artifact is modified or replayed.

| Retained input or comparison | Repository source |
| --- | --- |
| Exact complete odd-word source cylinder | `research_directions/first-passage-offsets/SOURCE_FILTER.md`; `research_report/sections/residual_carry_pruning.tex`, `carryprune:source` |
| Conditional occupation target | `research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md`, sections 4--6 |
| Finite-dictionary coverage and its hypotheses | `research_directions/phase-dictionary-units/FINITE_CENTER_ESCAPE.md`, sections 1--6 |
| Uniform distinct-orbit sparsity and its scope | `research_directions/orbit-code-separation/UNIFORM_ORBIT_SPARSITY.md`, sections 5--6 |
| Source-dependent run restrictions | `research_directions/structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md`, sections 1--4 |
