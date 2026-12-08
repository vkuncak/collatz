# Exact elimination across entries: what survives the cancellation

Working note, 8 December 2026, after frozen checkpoint
`77de963bcc4f64dda544eea515426620cfcf52a3`. No frozen source is modified.

**Outcome.** Exact linear cancellation of the incoming cofactor also
cancels the incoming exponential source power. A precise integer lattice
describes the combinations that keep a nonzero source coefficient. It
leaves a possible route through numerical cancellation, but no charge
upper bound or sufficiently small reduced-height target is proved here.

## 1. Retained affine transport

At incoming checkpoint a, write

\[
E=3^{L+a+2},\quad C=C_a,\quad Q=2^{S_a+7},\quad
M_a=C-Q,\qquad y_a=(E+C)/Q.
\]

C is the original cofactor starting from `C_0=13`. Let G_i be nested
complete words from a to b_i, with lengths t_i, totals V_i and ordered
numerators B_i. Exact affine transport gives

\[
C_{b_i}=3^{t_i}C+QB_i,\quad E_{b_i}=3^{t_i}E,
\quad M_{b_i}=3^{t_i}C+Q(B_i-2^{V_i}).                 \tag{1}
\]

Put `alpha_i=3^(t_i)` and `T_i=3^(t_i)+B_i-2^(V_i)`. Then

\[
M_{b_i}=\alpha_iM_a+QT_i,
\qquad E_{b_i}+M_{b_i}=2^{S_a+V_i+7}(y_{b_i}-1).
                                                               \tag{2}
\]

For an actual complete word the latter expression is divisible by
`2^(S_a+V_i+8)`, including the terminal oddness bit. These identities
use the entire incoming prefix. They do not require shallow guards;
guards and original terminal weights are separate information.

## 2. Exact cancellation and its precise scope

### Proposition 1. Linear cancellation

For coefficients lambda_i fixed independently of the formal incoming
variables E,C, put `A=sum_i lambda_i 3^(t_i)`. Then

\[
\sum_i\lambda_iM_{b_i}
=AC+Q\sum_i\lambda_i(B_i-2^{V_i}),\qquad
\sum_i\lambda_iE_{b_i}=AE.                           \tag{3}
\]

Thus the identity A=0 cancels C and E simultaneously. The surviving
relation contains only word data. **Proof:** substitute (1) and collect
coefficients.

For a nonzero integer coefficient vector, the inherited congruences then give only

\[
2^{1+\min_{\lambda_i\ne0}(V_i+v_2(\lambda_i))}
\mid\sum_i\lambda_i(B_i-2^{V_i}).                    \tag{4}
\]

For nested positive words this divisibility is automatic. Choose any
positive odd representative of the longest complete word's ordinary
source residue. Its shorter endpoints are odd as well. Apply (2)--(3)
to that representative, with Q as an external common scale. The right
side depends only on word data, so (4) follows without the prescribed
source. Clearing rational denominators can lose dyadic precision and
must be tracked.

Since E,C are both odd, a coefficient A that uniformly kills AC modulo
`2^h` for odd C also kills AE modulo `2^h`. Choosing A using particular
already-known cofactor digits is a different operation; those digits
remain part of the arithmetic input.

Word lengths, totals, numerators, phase and slack data may be retained
as fixed coefficients in this algebraic identity. Its conclusion is
about the explicit incoming E,C terms. If a coefficient separately
inserts E, a source checkpoint, or other independent source data, that
dependence remains and its height must be accounted for. The result
does not erase information already present in the coefficients.

### Proposition 2. Rational functions of transported total states

Let K be a characteristic-zero field of fixed word data, and let E,C
be algebraically independent indeterminates. Any rational expression
in

\[
R_i=\alpha_i(E+C)+Q(B_i-2^{V_i})
\]

belongs to K(E+C). If it is independent of C as a rational identity,
then it belongs to K and is independent of E as well.

**Proof.** Write the expression as H(E+C). If it is also G(E), set
Z=E+C to obtain `H(Z)=G(E)` in K(E,Z). Rational functions of
independent variables can be equal only when both are constant over K;
cross multiplication and coefficient comparison proves this directly.
QED.

This concerns identities, not accidental numerical cancellation. It
does not include separate relations for C, individual E_i and M_i as
independent inputs, ordinary-parameter information, or Archimedean
bounds. In particular `C_a=13*3^a+128B(P_a)` is additional full-prefix
data. Substituting it restores that large prefix cofactor unless a
further height-saving cancellation is proved. No general impossibility
claim about such methods is made.

## 3. Exact lattice of combinations retaining a source coefficient

Include the incoming endpoint itself, represented by `(1,M_a)`, and
put `g=gcd(T_1,...,T_s)>=0`, with g=0 if every T_i vanishes.

### Theorem 3

The integer span of
`(1,M_a),(alpha_1,M_(b_1)),...,(alpha_s,M_(b_s))` is exactly

\[
\boxed{\mathcal L=
\{(A,D):D=AM_a+Qg z,\quad A,z\in\mathbb Z\}.}         \tag{5}
\]

For g>0 its determinant is Qg. For g=0 it has rank one and every
nonzero ratio D/A equals M_a. If g>0, first divide a representation
(A,z) by its common divisor. When the resulting A is odd,

\[
\gcd(A,D)=\gcd(A,g).                                 \tag{6}
\]

**Proof.** Subtract alpha_i copies of the incoming generator from the
ith generator to obtain `(0,QT_i)`. Bezout's identity makes their
span `(0,Qg Z)`, proving (5). For primitive (A,z),
`gcd(A,D)=gcd(A,Qgz)=gcd(A,Qg)`. Since Q is a power of two and A
is odd, this equals `gcd(A,g)`. QED.

Under the primitive odd-A hypothesis, reduction of `-A/D` removes
only an odd divisor of g after the
initial common scaling. This limits cancellation by a common factor;
it does **not** prevent numerical cancellation between the two terms
`AM_a` and `Qg z` in D. The dyadic precision of a chosen combination
must still be tracked from its coefficients and (2). The lattice is not
by itself a new high-precision source certificate.

### Corollary 3.1. A bounded first word controls this gcd

On the 910-word complete cutoff-nine envelope,

\[
-65012\le T_G\le1516,                                \tag{7}
\]

attained by `(9,7)` and `(7,1,1,1)`, respectively. If one such
nonneutral word is included among the G_i, g divides its nonzero T.
Additional endpoints then change this lattice only by reducing a
divisor of that bounded integer. This is not an upper bound on the
number of endpoints.

**Proof.** Write G as an internal word of length ell<=3 and total
w<=9, followed by a crossing c<=7. Then
`T_G=3(3^ell+B_int)-2^w(2^c-1)`. For nonempty internal words,
`3^ell+B_int>=4`, proving the lower bound. The empty case is
`4-2^c>=-124`. For the maximum take c=1 and place all extra
internal valuation in its first position, maximizing every ordered
numerator term. For ell=0,1,2,3 the respective maxima are
2,10,292,1516. This proves (7). Also T_G=0 exactly for all-two
words: T=0 means the formal endpoint from 1 is the odd integer 1,
so complete-word actualness forces the actual all-two word of 1.
QED.

If the first usable nonneutral word has an unbounded intervening gap,
the bounded constant assertion does not apply to it. This restriction
must not be suppressed when selecting separated charged blocks.

## 4. Controls on two possible overinterpretations

### 4.1 Actual base entries leave an ordinary word identity

The recorded actual base entries 207 to 209 to 212 use `(2,3)` and
then `(1,1,1)`. Relative to 207 their `(length,total,numerator)` data
are `(2,5,7)` and `(5,8,797)`. The cancelling combination is

\[
27M_{209}-M_{212}=-1216Q.
\]

It kills the exponential term as well. In actual state notation it is

\[
27(y_{209}-1)-8(y_{212}-1)=-38,
\]

exactly the ordinary affine identity for `(1,1,1)`. The arbitrary
positive odd starts 337,849,1361 also realize `(2,3,1,1,1)` and
satisfy the identical second-to-fifth-checkpoint relation. Those small
examples assert neither the original target nor prescribed-source guards.

### 4.2 Large individual cofactors allow small numerical combinations

Set `S_a=51`, `Q=2^58`, `K=65536`, and `M_a=16QK+1`. Use
G=(2,3), so alpha=9, T=-16 and `M_b=9M_a-16Q`. With
`u=1-9K`, `v=K`,

\[
u+9v=1,\qquad uM_a+vM_b=1.                           \tag{8}
\]

Both individual M values are large, but the resulting `(A,D)=(1,1)`
has reduced rational target -1 of height zero.

This can satisfy the incoming local height/guard inequalities and have
an actual **ordinary local** word. Put L=24 and

\[
E=Q(16\cdot2^{24}+16)-1,\quad C=M_a+Q,\quad
y_a=(E+C)/Q=16\cdot2^{24}+16K+17.
\]

Then `Gamma_a=E/(Q2^L)>16`, `e_a=C/(Q Gamma_a)>2^16`, and the
integer y_a really starts with valuations `(2,3)`. In the free relative
phase defined by this constructed Gamma_a, its entry slack is four
and the successive barrier rises are 1 and 2. This is a guarded charged
local block for that phase; the original prescribed global phase is
not asserted. Moreover `E=-1 mod 8`, whereas every
power of three is 1 or 3 modulo eight. **E is not the prescribed
exponential source power.** This is not a counterexample to an actual
prescribed-source theorem or source budget.

The example disproves an extension of the individual-height lemma to
all linear combinations based only on these local normalized hypotheses.
It also shows what a successful bridge would have to establish: enough
actual charge would need to force a small combination while retaining
the true source power and sufficient dyadic precision. This example
has no such charge-to-cancellation implication.

## 5. Result of this attempt

No source charge upper bound follows from exact cofactor elimination.
Identical cancellation removes the incoming exponential; the stated
rational-state identities have the same limitation. The noncancelling
coefficient lattice is explicit, but a small reduced target and its
required precision remain separate unproved inputs.

A substantive next step must use an independent relation from the full
prefix, ordinary parameter or retained endpoint case. It must bound the
height **after reduction** for a combination with nonzero incoming
source coefficient, and prove a large enough dyadic valuation after
all coefficient factors are accounted for. Neither conclusion has been
shown to follow from the number of charged entries.
