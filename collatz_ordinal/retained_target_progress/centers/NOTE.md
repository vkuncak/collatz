# Smaller coalescing obligations and a complete successor phase

Date: 6 December 2026. This note proves parameterized extensions of the
earlier fixed-defect coalescence catalog and classifies a further complete
phase after a Mersenne exit. All comparisons retain the original input.
No convergence of an unverified smaller input is assumed.

The new constructive classes include all three fixed defects and the
reset family. Their first members can have enormous exponents; the
certificates below use modular arithmetic and affine identities, without
constructing those integers or following their enormous forward orbits.
The results are elementary paper proofs with exact supporting checks;
no novelty or Lean-formalization claim is made.

## 1. Exact one-phase predecessors

Let `C(n)=n/2` for even `n`, and `C(n)=(3n+1)/2` for odd `n`. A word
lists chronological parity decisions. A complete phase `1^a 0^b`, with
`a,b>=1`, consists of a maximal odd run and its maximal following even
run, ending at an odd integer `Y`.

**Lemma 1.** Let `Y>1` be odd and let `a,b>=1`. If

\[
3^a\mid 2^bY+1,\qquad
m=2^a\frac{2^bY+1}{3^a}-1,                              \tag{1}
\]

then `m` is a positive odd integer and the actual complete phase from
`m` is `1^a0^b`, with endpoint `Y`. Moreover,

\[
m<Y\quad\Longleftrightarrow\quad 3^a>2^{a+b}.          \tag{2}
\]

**Proof.** The quotient `h=(2^bY+1)/3^a` is positive and odd. Starting
at `m=2^a h-1`, the first `a` values are given by
`C^i(m)=3^i2^{a-i}h-1`. They remain odd before time `a`, where the
value becomes `3^a h-1=2^bY`. This has valuation exactly `b`, so the
following even run has exactly that length. The phase formula is

\[
Y=\frac{3^a m+(3^a-2^a)}{2^{a+b}}.                    \tag{3}
\]

If its multiplier is greater than one, its positive offset gives
`Y>m`. Conversely, if `3^a<2^{a+b}`, then

\[
Y-m=\frac{(3^a-2^{a+b})m+(3^a-2^a)}{2^{a+b}}<1.
\]

Since this difference is an integer, it cannot be positive. Equality
of the powers of two and three is impossible. This proves (2).
For the smaller-source case, `a>=2`, so `m>=3`. More generally a
phase ending at `Y>1` cannot have already reached one, whose continued
orbit stays in `{1,2}`. No stopped execution is extended past one.

The necessity in (2) uses integrality. It is stronger than treating an
expanding slope as merely a sufficient construction hypothesis.

**Minimality consequence.** If an actual trajectory from the original
`n` reaches `Y`, and (1) supplies `0<m<n` reaching the same `Y`, then
`n` cannot be the least nonterminating start, or the least start with
an unbounded orbit. This reduces its convergence obligation to the
strictly smaller input `m`; it does not by itself prove convergence.
It also does not by itself exclude the minimum *on* a nontrivial cycle,
because `m` could be a smaller preperiodic entry to that cycle.

## 2. A systematic infinite family of Mersenne guards

For each positive integer `b`, define the exact threshold

\[
A_b=\min\{a\ge1:3^a>2^{a+b}\}.                         \tag{4}
\]

Only odd `b` can yield a phase predecessor of a Mersenne target
`n_L=2^L-1`: the divisibility condition becomes

\[
2^{L+b}\equiv2^b-1\pmod{3^a},                         \tag{5}
\]

whose right side would be divisible by three for even `b`. For odd
`b`, the right side is a unit. The element two has exact order
`2*3^{a-1}` modulo `3^a`, so (5) determines one residue class for `L`.
That class is odd, because its discrete logarithm before subtracting
`b` is even.

The exact order assertion follows inductively from
`v_3(4^{3^r}-1)=r+1`; its order equals the number of units, so all
units occur. The checker constructs the discrete logarithm by testing
the three lifts at each successive power of three.

**Theorem 2 (minimal one-phase guard).** For every odd `b>=1`, let
`ell_b` be the unique residue modulo `M_b=2*3^{A_b-1}` satisfying

\[
2^{\ell_b+b}\equiv2^b-1\pmod{3^{A_b}}.
\]

For every positive exponent `L=ell_b (mod M_b)`, the positive integer

\[
m=2^{A_b}\frac{2^{L+b}-2^b+1}{3^{A_b}}-1              \tag{6}
\]

is strictly smaller than `2^L-1` and reaches it along the complete
phase `1^{A_b}0^b`. Larger choices of `a` for the same `b` give subsets
of this guard, so (4)--(6) characterize exactly which Mersenne targets
have a smaller one-phase predecessor.

**Proof.** Lemma 1 applies with `Y=2^L-1`; (4) gives strict smallness.
The value `L=1` cannot satisfy the guard: one has
`3^{A_b}>2^{A_b+b}>=2^{b+1}>2^b+1`, so the required divisibility
is impossible. Hence each stated positive exponent has `n_L>1`.
If any larger `a` gives a smaller predecessor, Lemma 1 gives
`a>=A_b`, and its divisibility implies that for `A_b`. Conversely the
minimal guard constructs the smaller predecessor explicitly.

### 2.1 New classes outside the previous catalog

The first four odd choices of `b` are already covered by the old
seventy-clause catalog. The next two give new infinite exclusions:

| `b` | `A_b` | Exponent residue `ell_b` | Modulus `M_b` | Relation to old catalog |
| ---: | ---: | ---: | ---: | --- |
| 1 | 2 | 5 | 6 | Existing class |
| 3 | 6 | 391 | 486 | Lies in `L=13 (mod 54)` |
| 5 | 9 | 2,283 | 13,122 | Lies in `L=825 (mod 1458)` |
| 7 | 12 | 244,571 | 354,294 | Lies in `L=5 (mod 6)` |
| 9 | 16 | **20,795,329** | **28,697,814** | Old surviving residue `1333 (mod 1458)` |
| 11 | 19 | **365,512,503** | **774,840,978** | Old surviving residue `651 (mod 1458)` |

For the first new class, the entire symbolic certificate is

\[
\begin{gathered}
2^{20795329+9}\equiv511\pmod{43046721},\\
43046721=3^{16}>2^{25}=33554432,\\
m=\frac{33554432\,n-42981185}{43046721},\qquad
C^{25}(m)=n\quad\text{along }1^{16}0^9.
\end{gathered}                                                       \tag{7}
\]

The congruence is checked with modular exponentiation. No integer
`2^{20795329}` is needed. The stored survey continues this construction
through every odd `b<=41`; its exact new classes and their projections
to the previous residue sets are in `receipt.json`.

### 2.2 Every old residual class has a strictly finer removable lift

Let `r` be any odd exponent residue modulo `1458`. Modulo `3^7=2187`,
the target residue `2^r-1` is a unit. There is a unique odd
`b` in `{1,3,...,1457}` with

\[
2^b(2^r-1)\equiv-1\pmod{2187}.                       \tag{8}
\]

For an old surviving residue, the first four rules in the table imply
`b>=9`, hence `A_b>=16`. The guard of Theorem 2 then lifts (8) to
one full residue modulo `2*3^{A_b-1}`, whose projection is exactly `r`.
It supplies an infinite removable subfamily **inside every one of the
438 previous Mersenne residual classes**. The checker verifies (8)
for all 438 classes, including uniqueness at this base modulus.

This does not remove an entire old residue class. Every finite
collection of these rules leaves an explicit infinite class:
`L=1` modulo their common period and `1458`. The old catalog retains
residue one, while no rule can contain exponent one, as proved above.
Taking larger exponents in that same residue gives nonterminal inputs
missed by the entire finite collection.

For a quantitative finite statement, `A_{b+2}>=A_b+3`: by minimality
`(3/2)^{A_b-1}<=2^b`, so
`(3/2)^{A_b+2}<2^{b+2}`. The density of a guard is
`1/(2*3^{A_b-1})`. Since the first four are already excluded, any
finite collection of the remaining rules removes at most

\[
\frac{27}{26}\frac1{2\,3^{15}}
\]

of all exponent positions, or at most

\[
\boxed{\frac1{8301852}}
\]

of the old Mersenne residual, whose density is `438/1458`. This bounds
finite unions of periodic classes. It does not silently interchange
an infinite union and natural density. The separate component
`collatz_ordinal/retained_target_progress/generator/NOTE.md` treats
the full unbounded collection with explicit counting-error control.

## 3. New coalescing classes for defects five and seventeen

Let `c in {5,17}`, let `L>=5` be odd, and put

\[
n=2^L-c,\qquad Y=C(n)=3\,2^{L-1}-d,\qquad
d=(3c-1)/2.
\]

This `Y` is odd. Choose `b=4 (mod 6)`, set `a=A_b+1`, and put
`K=(d2^b-1)/3`. The integer `K` is one modulo three. The congruence

\[
2^{L+b-1}\equiv K\pmod{3^{a-1}}                      \tag{9}
\]

determines one odd exponent class modulo `2*3^{a-2}`. Under this
guard, Lemma 1 constructs an integer `m` with

\[
C^{a+b}(m)=Y=C(n),\qquad
m=\frac{3\,2^{a+b-1}n+2^{a+b-1}+2^a-3^a}{3^a}.      \tag{10}
\]

Here `3^{a-1}>2^{a+b-1}` by the definition of `A_b`. The coefficient
of `n` in (10) is therefore below one, and its constant term is
negative, since

\[
2^{a+b-1}+2^a-3^a
<2^a-2^{a+b}<0.
\]

Consequently `0<m<n`: this comparison is with the original input,
not merely its larger checkpoint `Y`.

For `b=10`, `a=19`, equation (10) simplifies to the same smaller
source for both defects:

\[
m=\frac{268435456\,n-297767241}{387420489},\qquad
C^{29}(m)=C(n)\quad\text{along }1^{19}0^{10}.          \tag{11}
\]

The exact new guards are:

| Defect `c` | `K` | Exponent residue | Modulus | Old surviving residue modulo 1458 |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 2,389 | 150,859,871 | 258,280,326 | 611 |
| 17 | 8,533 | 152,993,511 | 258,280,326 | 1197 |

Both classes are outside the previous exclusion catalog. They supply
strictly smaller coalescing obligations for the original fixed-defect
inputs; neither asserts convergence of those obligations.

## 4. A new rule inside the reset obstruction family

For every `j>=1`, the reset input and its checkpoint are

\[
n_j=\frac{2^{6j+2}-13}{9},\qquad
Y=C^3(n_j)=\frac{9n_j+5}{8}=2^{6j-1}-1,
\]

with actual word `110` from `n_j` to `Y`.

**Theorem 3 (reset coalescence).** If

\[
j\equiv158860\pmod{177147},                            \tag{12}
\]

then

\[
m=\frac{131072\,n_j-103419}{177147}                    \tag{13}
\]

is a positive integer smaller than `n_j`, and its actual complete
phase `1^{13}0^7` reaches `Y=C^3(n_j)`.

**Proof.** The Mersenne guard (5) with `a=13,b=7` is

\[
L\equiv953159\pmod{1062882}.
\]

Substituting `L=6j-1` gives exactly (12). Lemma 1 supplies
`m=2^{13}(2^7Y+1)/3^{13}-1`; substituting the reset checkpoint gives
(13). Both the coefficient `131072/177147<1` and the negative
constant term certify `m<n_j`. Positivity and the actual maximal
phase follow from Lemma 1.

This is not the elementary direct-preimage class `j=0 (mod 3)`:
(12) has `j=1 (mod 3)`. Moreover it intersects the earlier raw-grammar
obstructions in explicit infinite classes:

\[
\begin{array}{ll}
j\equiv2638918\pmod{5668704}
 &\Longrightarrow j\equiv6\pmod{32},\\
j\equiv76332070\pmod{90699264}
 &\Longrightarrow j\equiv38\pmod{512}.
\end{array}                                                        \tag{14}
\]

Every input in these intersections has the previously established
forward grammar obstruction and the new strictly smaller coalescing
obligation simultaneously. The merger does not claim that the raw
grammar has learned to parse the missing phase, nor that a failed
parse signals nontermination.

## 5. An explicit infinite obstruction to every one-phase merger

**Theorem 4.** For every integer `r>=1`, put

\[
D=3^r,\qquad L=2D+1,\qquad N=2^L-1.
\]

There is no positive `m<N` whose one complete odd/even phase reaches
`N`, regardless of the lengths `a,b`. These exponents also survive
all clauses of the earlier fixed-defect catalog.

**Proof.** Suppose such a predecessor exists. By Lemma 1,
`3^a>2^{a+b}` and `3^a` divides `2^bN+1`. The source formula gives
`m>=2^a-1`, so `a<L`. Since `3^a<4^a`, expansion also gives `b<a`.
Thus `b<2D+1`. Equation (5) requires odd `b`, hence

\[
1\le b\le2D-1.                                      \tag{15}
\]

The original target satisfies

\[
v_3(N-1)=v_3(2(4^D-1))=r+1.
\]

If `D` does not divide `b`, the standard factorization of powers gives
`v_3(2^b+1)=1+v_3(b)<=r`. In the sum

\[
2^bN+1=(2^b+1)+2^b(N-1),
\]

the two valuations differ, so
`v_3(2^bN+1)=1+v_3(b)`.

By (15), the only remaining multiple of `D` is `b=D`. With `X=2^D`,

\[
2^bN+1=2X^3-X+1=(X+1)(2X^2-2X+1).
\]

Here `X=-1 (mod 3)`, and the second factor is `5=2 (mod 3)`.
Thus the same valuation formula holds for `b=D`. Every possible
choice therefore satisfies

\[
a\le1+v_3(b),\qquad
3^a\le3^{1+v_3(b)}\le3b<2^{b+1}\le2^{a+b},
\]

contradicting expansion. The strict elementary inequality
`3b<2^{b+1}` holds at `b=1` and persists at every positive integer
by induction.

For the old-catalog assertion, the residues of `L` modulo `1458`
are `7,19,55,163,487` for `r=1,...,5` and `1` for all `r>=6`.
Each is in its recorded Mersenne residual set. This is a finite
certificate comparison, distinct from the unbounded one-phase proof.

The result rules out this whole source grammar, not arbitrary
coalescences or first descent. In particular it does not say that
these positive integers are nonterminating.

## 6. The full successor phase for a substantial residual subclass

The previous complete-tail result stops the first maximal alternating
tail. For `L=3 (mod 4)`, that tail is one pair, but its endpoint is
even and has further forced halving steps. The next result includes
the entire maximal odd/even phase containing that pair.

**Theorem 5.** Let `L>=3` satisfy `L=3 (mod 4)`, set
`n=2^L-1`, and write `h=v_2(L+1)>=2`. Its first two complete
maximal phases have word

\[
1^L\,0\,1\,0^h
\]

and endpoint

\[
W_L=\frac{3^{L+1}-1}{2^{h+2}}.                        \tag{16}
\]

This complete prefix descends below the original target exactly for
`L=3`, where `W_3=5<7`. For every `L>=7` in the stated residue
class, every nonempty prefix remains above `n`, and

\[
\tau(2^L-1)>L+h+2.                                   \tag{17}
\]

**Proof.** The first phase is `1^L0`, ending at the odd value
`u=(3^L-1)/2=1 (mod 4)`. Its next odd run has length one.
The following value is `(3^{L+1}-1)/4`, whose valuation is exactly
`h`, by `v_2(3^{L+1}-1)=h+2`. This proves maximality and (16).

The final cumulative multiplier is

\[
\frac{3^{L+1}}{2^{L+h+2}}.
\]

For `s=L+1>=8`, one has `3^s>2s\,2^s`: it holds at `s=8`, and
the ratio `3^s/(s2^s)` strictly increases thereafter. Since
`2^h<=s`, the displayed multiplier is strictly above one. The
earlier initial odd run increases the multiplier; its first even
step leaves a multiplier greater than one; the last odd step then
increases it and the `h` halvings decrease it only to this expanding
endpoint. All prefixes therefore have expanding multipliers and
nonnegative affine offsets, proving (17). The sole remaining case
`L=3` is the exact orbit segment ending at five.

For the infinite family in Theorem 4, this gives the especially
simple successor classification

\[
h=\begin{cases}3,&r\text{ odd},\\2,&r\text{ even},\end{cases}
\qquad
W_L=\begin{cases}
(3^{2\cdot3^r+2}-1)/32,&r\text{ odd},\\
(3^{2\cdot3^r+2}-1)/16,&r\text{ even}.
\end{cases}                                                       \tag{18}
\]

Thus this explicit residual family defeats all smaller one-phase
predecessors and also remains above its original target through its
entire first successor phase. Any successful closure for it must use
a richer merger or continue beyond (18). No heuristic valuation
bound or assumption about all later centers is used.

## 7. Checks, scope, and remaining obligation

Run `python3 collatz_ordinal/retained_target_progress/centers/check_progress.py`.
The checker independently replays elementary shortcut steps for small
phase instances and representative symbolic rules, verifies all large
guards by modular exponentiation, reconstructs affine identities, and
checks every old-catalog projection. It verifies the explicit obstruction
over all allowable odd `b` for six initial parameters and checks the
complete successor phase over a stated finite range. `receipt.json`
records those ranges, exact counts, rule coefficients, CRT intersections,
the finite survey, and source hashes.

The new rules make some previously residual original targets depend on
strictly smaller inputs. They do not show that every input has such a
dependency, that all smaller obligations are already closed, or that an
arbitrary sequence of center transitions eventually descends. Theorem 4
and the separate density analysis identify explicit limits of the
one-phase inverse language; Theorem 5 supplies an exact further forward
phase on a family that remains outside it.
