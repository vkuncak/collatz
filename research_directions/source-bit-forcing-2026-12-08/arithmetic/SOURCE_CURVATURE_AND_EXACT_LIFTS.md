# Source curvature and exact inverse lifts

Date: 8 December 2026. Parent mathematical snapshot:
`ce24e17e00c842717728ec060a246727d5655d84`; parent report snapshot:
`6dd2c79f97bd6cc985b8e41a6120b04640120529`.

**Status.** The following are ordinary integer theorems about the exact
prescribed source, with separate finite modular controls. They strengthen
the inherited source isometry to an optimal affine congruence on every
parameter cylinder. They give a common low-bit inverse for the complete
charged-word vocabulary and an inversion algorithm whose precision
approximately doubles at each step. They do **not** prove the current
source weight target `W_(<=7)<=1500m`, a positive density restriction on charged
blocks, or the Collatz conjecture.

The source, original target and clock remain

\[
r_j=4+2^{54}j,\quad L_j=2\cdot3^{r_j}+1,\quad
N_j=2^{L_j}-1,\quad z_j=(3^{L_j+2}+13)/128,
\]

with ordinary `j>=0`. The odd trajectory starts at `y_0=z_j`, with
`2^{a_(i+1)}y_(i+1)=3y_i+1` and `S_i=sum_(h=1)^i a_h`.
The shortcut clock starts at `2z_j`, so `y_i` is at time `1+S_i`.
The certified prefix is
`P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1)`, of length 16 and total 51.
No future guard, critical total, endpoint band or source crossing is
asserted in the results below.

The inherited
[source isometry and finite-cylinder theorem](../../source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md)
give

\[
F(j):=(z_j-z_0)/2^{52}\in\mathbb Z,
\qquad v_2(F(j)-F(k))=v_2(j-k).                 \tag{1}
\]

Thus F is a permutation modulo every power of two. The frozen
[first-overweight source target](../../bounded-entry-carry-2026-12-08/NEXT_SOURCE_TARGET.md)
used the sufficient weight `512m`. The present
[first-block credit](../dynamics/FIRST_BLOCK_VARIATION_CREDIT.md)
raises the sufficient target to `1500m`; the first-overweight formulation
then uses reserve `T=1500m-100304`, with the same prefix, guard and
inverse-bit quantifiers. Neither source premise is proved here.

## 1. A finite binomial remainder lemma

### Lemma 1

If `u` is a positive even integer, `s=v_2(u)`, and `n>=2`, then

\[
v_2\big((1+u)^n-1-nu\big)=2s+v_2\binom n2.    \tag{2}
\]

**Proof.** The quadratic term has the displayed valuation. For `k>=3`,

\[
\binom nk=\binom n2\frac{2}{k(k-1)}\binom{n-2}{k-2}.
\]

Therefore the valuation of the kth term, minus the valuation of the
quadratic term, is at least

\[
(k-2)s+1-v_2(k(k-1))\ge1.
\]

Here only one of `k,k-1` is even, and
`v_2(k(k-1))<=floor(log2 k)<=k-2` for `k>=3`.
The quadratic term is the unique term of lowest valuation in the finite
binomial sum; it cannot cancel. QED.

We also use the elementary lifting identity
`v_2(D^n-1)=v_2(D-1)+v_2(n)` for `D=1 mod 4` and positive n.
For completeness, it follows by factoring out the odd part of n,
which contributes an odd geometric sum, and repeatedly using
`D^(2t)-1=(D^t-1)(D^t+1)` with `v_2(D^t+1)=1`.

## 2. Optimal affine precision on an exact source cylinder

Set

\[
A=3^{2^{54}},\qquad C=3^{162}.
\]

Then

\[
v_2(A-1)=56,\quad v_2(C-1)=3,\qquad
z_j=\frac{27C^{A^j}+13}{128}.                 \tag{3}
\]

The first two valuations follow from the same factorization identity
applied to powers of 3; the last equality uses
`L_j+2=162 A^j+3`.

For ordinary `J,K>=0`, define

\[
H_{J,K}(v)=\frac{F(J+2^K v)-F(J)}{2^K},\qquad
D_{J,K}=H_{J,K}(1).
\]

These are integers for ordinary `v>=0`, and `D_(J,K)` is odd by (1).

### Theorem 2. Exact curvature

For every ordinary `v>=2`,

\[
\boxed{v_2\big(H_{J,K}(v)-vD_{J,K}\big)
=K+56+v_2\binom v2.}                         \tag{4}
\]

For `v=0,1`, the difference is zero. In particular, uniformly for
ordinary `v>=0`,

\[
H_{J,K}(v)\equiv D_{J,K}v\pmod{2^{K+56}}.      \tag{5}
\]

The precision in (5) is optimal: at `v=2` the difference has valuation
exactly `K+56`, so a universal modulus `2^(K+57)` is false.

**Proof.** Put

\[
s=K+56,\quad Q=A^{2^K}=1+q,\quad T=A^J,
\quad b=C^{Tq}-1,\quad x_v=(Q^v-1)/q.
\]

The integer q has valuation s, the integer b has valuation `s+3`,
and T is odd. Since `A^(J+2^K v)=T Q^v=T(1+q x_v)`,

\[
H_{J,K}(v)
=\frac{27C^T}{2^{s+3}}\big((1+b)^{x_v}-1\big),
\qquad D_{J,K}=\frac{27C^T b}{2^{s+3}}.       \tag{6}
\]

Applying Lemma 1 to `(1+q)^v` and dividing by q gives

\[
v_2(x_v-v)=s+v_2\binom v2.                   \tag{7}
\]

The geometric sum x_v satisfies

\[
v_2(x_v)=v_2(v),\qquad
x_v-1=Q\frac{Q^{v-1}-1}{q},\qquad
v_2(x_v-1)=v_2(v-1).
\]

Consequently `v_2(binomial(x_v,2))=v_2(binomial(v,2))`.
Decompose the numerator in (6) after subtracting its linear term as

\[
(1+b)^{x_v}-1-vb
=b(x_v-v)+\big((1+b)^{x_v}-1-x_vb\big).       \tag{8}
\]

By (7), the first summand has valuation
`2s+3+v_2(binomial(v,2))`. By Lemma 1, the second has valuation
`2s+6+v_2(binomial(v,2))`. These valuations differ by three;
the first is strictly smaller. Division by `2^(s+3)` in (6), whose
other factor is odd, proves (4). The cases 0 and 1 follow directly
from the definition. QED.

This proof uses finite binomial expansions at ordinary integer
arguments. It does not assume an analytic extension of the source,
exchange limiting operations, or materialize any nonbase full source.

### Corollary 2.1. The whole incoming word is retained

Let W be a complete positive word of length a, total `S=K+51`, extending
P. Let J be any ordinary nonnegative parameter in its inverse cylinder.
For `v>=0`, denote by `y_a(J+2^K v)` the actual checkpoint after the
same complete word W. Put

\[
\mathcal H_{W,J}(v)=
\frac{y_a(J+2^K v)-y_a(J)}2,
\qquad \mathcal D_{W,J}=3^aD_{J,K}.
\]

Then

\[
\mathcal H_{W,J}(v)=3^aH_{J,K}(v),             \tag{9}
\]

so the exact valuation (4) and affine precision (5) hold unchanged
for `mathcal H` and `mathcal D`.

**Proof.** All parameters in the cylinder realize W by the inherited
complete-word theorem. Subtract their exact identities
`2^S y_a=3^a z+B(W)`, divide by two and use `S=K+51`.
The factor `3^a` is odd. QED.

The theorem does not replace the incoming checkpoint by an arbitrary
odd integer. Its derivative is computed from the exact source and the
entire fixed word. A parameter-cylinder comparison does, however,
compare different `L_j` and `N_j`; it supplies no common moving guard
or shallow-state assertion for those different parameters.

## 3. One low-bit slope for every cylinder

Define the odd integer

\[
d_*:=D_{0,0}=(z_1-z_0)/2^{52}.
\]

### Theorem 3. Uniform slope modulo `2^55`

For all ordinary `J,K>=0`,

\[
\boxed{D_{J,K}\equiv d_*\pmod{2^{55}}.}       \tag{10}
\]

For fixed K, the stronger comparison
`D_(J,K)=D_(0,K) mod 2^56` holds. The successive base slopes satisfy

\[
v_2(D_{0,K+1}-D_{0,K})=K+55.                 \tag{11}
\]

Thus the common 55-bit precision in (10) cannot be increased to 56
uniformly over all K.

**Proof.** Fix K, and use `q=A^(2^K)-1`, `s=K+56`, `T=A^J`, and
`b_0=C^q-1`, so `v_2(b_0)=s+3`. The exact factorization of the slope is

\[
D_{J,K}=D_{0,K}\,C^{T-1}
\frac{(1+b_0)^T-1}{b_0}.                    \tag{12}
\]

Since `T=1 mod 2^56`, the first extra factor is 1 modulo `2^59`.
The geometric sum forming the second extra factor is congruent to
`T=1 mod 2^56`, because every summand is 1 modulo `2^(s+3)`.
This proves the fixed-K comparison.

To compare adjacent K, put `q'=A^(2^(K+1))-1=2q+q^2`, `b=C^q-1`,
and `c=C^(q^2)-1`. Then

\[
C^{q'}-1=2b+b^2+(1+b)^2c,
\]

and the exact slope difference is

\[
D_{0,K+1}-D_{0,K}
=\frac{27C}{2^{s+4}}\big(b^2+(1+b)^2c\big).  \tag{13}
\]

The two summands have valuations `2s+6` and `2s+3`, respectively.
They cannot cancel at the latter valuation. Subtracting the denominator
valuation `s+4` gives `s-1=K+55`, proving (11).
Sum the finite consecutive differences from 0 to K, each divisible
by `2^55`, and combine with (12). The difference from K=0 to K=1
has valuation exactly 55, proving the precision limitation. QED.

Exact bounded modular evaluation gives

\[
d_*\bmod2^{55}=23644743928389883,
\qquad d_*\bmod2^{14}=8443.                 \tag{14}
\]

These constants are reproducible without constructing `z_1`: to
compute `z_j mod 2^b`, compute `3^r_j mod 2^(b+4)`, reduce
`E=2*3^r_j+3 mod 2^(b+5)`, compute `3^E+13 mod 2^(b+7)`, and divide
the resulting multiple of 128 by 128. The order of 3 modulo
`2^(b+7)` divides `2^(b+5)`, by the lifting identity. The verifier
checks this modular calculation against the fully materialized base
source and uses it only at finite stated precisions for nonbase j.

### Corollary 3.1. An explicit inverse for a complete charged word

In the setting of Corollary 2.1, let G be a proposed following nonempty
positive word of length k, total V and ordered numerator B(G). If `1<=V<=55`,
then its unique inverse refinement `0<=v_G<2^V` is

\[
\boxed{v_G\equiv d_*^{-1}3^{-(a+k)}
\frac{2^V-B(G)-3^k y_a(J)}2\pmod{2^V}.}      \tag{15}
\]

In particular all the at-most-448 complete charged words supplied by
the bounded-entry theorem, **when the crossing is guarded**, have
`V<=14`, and one may use `d_*=8443 mod 2^14` in (15).

**Proof.** The numerator divided by two is an integer: B(G) and
`3^k y_a(J)` are odd, whereas V is positive. The full terminal-odd
word condition is

\[
3^k\big(y_a(J)+2\mathcal H_{W,J}(v_G)\big)+B(G)
\equiv2^V\pmod{2^{V+1}}.
\]

By Theorems 2 and 3 and (9), `mathcal H(v)=3^a d_* v mod 2^V`
when `V<=55`; indeed `K+56>=56`. The odd coefficient is invertible,
so solving the congruence gives (15). The inherited vocabulary bound
gives V at most 14, with its stated following-guard hypothesis. QED.

The zero-refinement condition remains exactly

\[
v_G=0\quad\Longleftrightarrow\quad
3^k y_a(J)+B(G)\equiv2^V\pmod{2^{V+1}}.     \tag{16}
\]

The new common multiplier in (15) relates all candidate refinements
at one complete prefix. It does not make (16) impossible, bound the
number of its successive occurrences, or justify treating nested
refinements as independent events. The base source has the already
recorded consecutive zero refinements at anchors 207, 209, 212, 214;
the new verifier reproduces them as a negative control on local
forcing claims. This base example does not refute the nonbase
first-overweight target.

## 4. An exact inverse with doubling precision

### Proposition 4

Let c be a residue modulo `2^B`, `B>=1`. There is an algorithm for the
unique inverse `0<=J<2^B`, `F(J)=c mod 2^B`, with at most the least
positive t satisfying

\[
B\le56(2^t-1)                              \tag{17}
\]

lifting stages. Each stage is an exact modular operation and increases
the current precision from K to at most `2K+56`.

**Proof and algorithm.** Start with `K=0,J=0`, a valid inverse modulo
one. If `K<B`, put

\[
V=\min(B-K,K+56),\quad
E=\frac{(c-F(J))\bmod2^{K+V}}{2^K},\quad
D=H_{J,K}(1)\bmod2^V.
\]

The division is integral because the current inverse is correct modulo
`2^K`, and D is odd. Set

\[
v=D^{-1}E\bmod2^V,\qquad
J\leftarrow J+2^K v,\qquad K\leftarrow K+V.
\]

Theorem 2 gives `H_(J,K)(v)=Dv mod 2^V` at the old J,K, so the
updated J is the correct inverse at the new precision. Its canonical
range is maintained by `0<=v<2^V`. The inherited isometry makes this
inverse unique. Before the final capped step, `K_(t+1)=2K_t+56`,
`K_0=0`, hence `K_t=56(2^t-1)`. QED.

For a complete word W extending P, of total S and length a, set
`B=S-51`, form

\[
R(W)=(2^S-B(W))3^{-a}\pmod{2^{S+1}},\quad
c=\frac{R(W)-z_0}{2^{52}}\pmod{2^B},        \tag{18}
\]

where division is performed on a residue divisible by `2^52`.
The algorithm returns exactly the inherited canonical inverse J(W).
The terminal oddness bit in `2^(S+1)` is retained.
For W=P itself, B=0 and the canonical inverse is 0 modulo one;
no lifting stage is required.

The stage bound is `O(log B)`, **not** an assertion of small bit
complexity in r. At a moving shallow source prefix,
`B>=3^r-36`; even representing the output or modulus can require B
bits. The algorithm changes how finite modular information is lifted;
it does not compute a nonbase trajectory or prove a uniform charge
inequality by finite verification.

## 5. What remains to be proved

For the actual ordinary parameter j at any shallow anchor, the incoming
canonical inverse already equals j, although its precision K is much
larger than `bit_length(j)`. A prescribed-source extension therefore
requires the exact residue in (15) to be zero. To obtain the desired
weighted upper bound, one still needs a relation between the **number
and weights** of these zero-refinement events and the whole evolving
incoming prefix.

A concrete stronger target for this local route is the following
deterministic exclusion: on every candidate first-overweight prefix
with the quantifiers of `NEXT_SOURCE_TARGET.md` and the updated threshold
`T=1500m-100304`, agreeing with j below `bit_length(j)`,
at least one completed bounded-entry charged block, or one intervening
gap, has a nonzero inverse lift above those low bits. Equations (4)
and (15) give exact lift formulae whenever the chosen increment is
within the proved precision; a longer gap can be split into the
certified stages of Proposition 4. None of these formulae supplies the
needed nonzero event. In particular the existence of a common unit
multiplier cannot be used as a lower bound on an integer numerator
that may vanish modulo the required power of two.

The useful new conclusion is structural and computational: all short
source extensions use a common linear inverse, and general lifts have
an explicit optimal affine precision. The substantive moving source
occupation theorem remains open.

## 6. Verification scope and provenance

`verify_source_lifts.py` executes fresh exact controls and writes
`validation.json`, binding this note, its report fragment, the driver
and its frozen dependencies by SHA-256. It checks finite binomial
remainders, exact curvature including the next-bit negative control,
the universal slope, independent bit-by-bit and doubling inverses,
full-word source cylinders and the actual base example. No random
sampling, floating-point source arithmetic or nonbase full source is
used. A full word-cylinder check is not a shallow-state or
original-target guard check at its new parameter.

The ordinary proofs above are the basis for the uniform statements;
the finite checks are formula and boundary controls. There is no Lean
replay, external peer review, or claim of priority beyond this project's
frozen source-isometry checkpoint.
