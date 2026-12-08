# The exact lattice at a prescribed dyadic precision

Working note, 8 December 2026. This continues the frozen cofactor
component at `cba54f8743c93f79a779454a1b716afacc4784ce` without editing it.

**Result.** If a positive valuation word contains a valuation one whose
incoming precision is at most B, and B does not exceed the last endpoint's
precision, then the precision-weighted endpoint rows generate exactly
one dyadic congruence lattice of index `2^B`. Four selected rows already
suffice. Every pair in that lattice has a coefficient representation
preserving precision B; no bound on those coefficients is asserted.
Odd common-factor reduction stays in the same lattice. This gives an
exact small-height selection problem, not a theorem producing a small
pair from excessive charge.

## 1. Full-prefix data and the source-power residue

Fix an incoming anchor a, its valuation sum `s_0=S_a>=0`, and its full
incoming odd cofactor `C_0=C_a`. These are the inherited values; in the
prescribed source application the cofactor starts at 13 before the
entire incoming prefix and is never reset here. Take a nonempty positive
valuation word

\[
(c_1,\ldots,c_K),\qquad c_i\ge1.
\]

Use local indices only in this note:

\[
s_i=s_0+\sum_{j=1}^i c_j,\quad Q_i=2^{s_i+7},\quad
P_i=s_i+8,\quad C_{i+1}=3C_i+Q_i,\quad M_i=C_i-Q_i.
\]

Thus `M_i` means the original `M_(a+i)`. Each `C_i` and `M_i` is odd,
and the exact shifted recurrence is

\[
M_{i+1}=3M_i+Q_i(4-2^{c_{i+1}}).                   \tag{1}
\]

Let `v_i=(3^i,M_i)` for `0<=i<=K`. Since the correction in (1) is
divisible by `2^(P_i)` and the P values increase strictly, the unique
residue

\[
E_0\equiv-3^{-K}M_K\pmod{2^{P_K}}                 \tag{2}
\]

satisfies every shorter terminal-odd congruence

\[
3^iE_0+M_i\equiv0\pmod{2^{P_i}}\qquad(0\le i\le K).
                                                               \tag{3}
\]

Indeed, (1) gives `M_K==3^(K-i)M_i mod 2^(P_i)`. Reduce (2) to that
modulus and cancel the odd power of three. The residue `E_0` is odd.
In the actual prescribed source its value is

\[
E_0\equiv3^{L+a+2}\pmod{2^{P_K}}.
\]

For formal words, (2) is a source-power *residue*, not an assertion
that any representative is the prescribed power of three.

There is always an ordinary positive odd realization of the selected
word compatible with this residue. Choose a sufficiently large positive
representative E of (2) and put

\[
y_i=\frac{3^iE+C_i}{Q_i}.
\]

By (3), every `y_i` is an odd integer. Choose E large enough that all
are positive. The cofactor recurrence gives
`3y_i+1=2^(c_(i+1)) y_(i+1)`, so the exact successive valuations are
the specified letters. This realizes the word from the incoming anchor;
it does not identify that anchor with the original exponential source.
No guard, charge, phase, or future endpoint is assumed by this algebraic
realization.

## 2. The precision-weighted row lattice

Fix an integer target precision B with `0<=B<=P_K`. Put

\[
t_i=\max(0,B-P_i),\quad \widehat v_i=2^{t_i}v_i,
\qquad
\mathcal L_B=\sum_{i=0}^K\mathbb Z\widehat v_i.
\]

An original coefficient vector preserves the guaranteed precision B
exactly when each nonzero coefficient obeys

\[
P_i+v_2(\lambda_i)\ge B,
\quad\text{equivalently}\quad 2^{t_i}\mid\lambda_i.
                                                               \tag{4}
\]

Thus `L_B` is precisely the set of pairs obtained using this
coefficientwise guarantee. Equation (3) immediately gives the inclusion

\[
\mathcal L_B\subseteq\Lambda_B(E_0):=
\{(A,D)\in\mathbb Z^2:D+E_0A\equiv0\pmod{2^B}\}.
                                                               \tag{5}
\]

The congruence lattice on the right has index `2^B` for B>=0, since
`(A,D) -> D+E_0 A mod 2^B` is onto. The theorem below automatically
has `B>=P_l>=8`.

### Theorem 1. Exact precision-constrained lattice

Suppose there is an index `0<=l<K` such that

\[
c_{l+1}=1,\qquad P_l\le B\le P_K.
\]

Then

\[
\boxed{\mathcal L_B=\Lambda_B(E_0),\qquad
       [\mathbb Z^2:\mathcal L_B]=2^B.}              \tag{6}
\]

In fact the four weighted rows with indices in `{0,l,l+1,K}` already
generate this lattice; repeated indices are included only once.

**Proof.** The valuation one gives `P_(l+1)=P_l+1` and, by (1),

\[
v_{l+1}-3v_l=(0,2^{P_l}).
\]

Consequently the weighted rows have the explicit vertical combination

\[
v:=\begin{cases}
\widehat v_{l+1}-3\widehat v_l,&B=P_l,\\
2\widehat v_{l+1}-3\widehat v_l,&B\ge P_l+1
\end{cases}
=(0,2^B).                                                   \tag{7}
\]

In the second case both terms equal `2^(B-P_l)` times their
corresponding unweighted terms. In the first neither adjacent row
is scaled.

The first coordinates of rows zero and K are `2^(B-P_0)` and `3^K`:
`P_0<=P_l<=B` and `B<=P_K`. They are coprime. Choose integers `u_0,u_K`
with `u_0*2^(B-P_0)+u_K*3^K=1`; their row combination is `w=(1,d_0)`.
By (5), `d_0+E_0` is divisible by `2^B`, so w and the vertical
vector (7) also generate `(1,-E_0)`.

These last two vectors generate every pair in `Lambda_B(E_0)`.
Both belong to the span of rows `0,l,l+1,K`, while (5) gives the
reverse inclusion. Equality and the four-row assertion follow, and
the index is `2^B`. QED.

The direct generator argument was supplied by the lead during review.
There is also an independent determinant check. If G is the suffix
from l to K, its shifted target has valuation one: in the expansion

\[
T_G=\sum_{j=0}^{K-l-1}3^{K-l-1-j}2^{W_j}
                         (4-2^{c_{l+j+1}}),\qquad W_0=0,
\]

the first summand has valuation one and every later summand is
divisible by four. Thus

\[
v_2\det(v_l,v_K)=P_l,\qquad
v_2\det(\widehat v_l,\widehat v_K)=B.              \tag{8}
\]

Furthermore
`det(v_0,v_(l+1))-3det(v_0,v_l)=2^(P_l)`, so the unweighted minors
have odd gcd one. Dyadic weighting preserves their odd gcd. Since
every weighted minor is divisible by `2^B`, (8) gives their exact
gcd `2^B`, consistent with the direct proof.

Neither hypothesis can be dropped without replacement. An all-two word
has `M_i=3^iM_0`, so its row lattice has rank one. Even a nonneutral
word without a valuation one need not work: the one-letter word `(3)`
at `B=P_0` has index `2^(B+1)`. For the word `(2,1)`, its first one has
incoming precision `P_1=P_0+2`; at `B=P_0` the lattice has index
`2^(B+2)`. These are exact determinant calculations, and show why an
available valuation one must occur at or before the requested precision
in this theorem. If `B>P_K`, every weighted first coordinate is even,
so the lattice cannot contain any pair with odd A.

## 3. Constructive converse and odd reduction

The equality in (6) has a coefficient-level converse, not merely a
comparison of formal congruences. It can be obtained by integer
Euclidean algorithms as follows.

Use the first-coordinate Bezout coefficients of rows zero and K to
form `w=(1,d_0)`, and use (7) to form `v=(0,2^B)`. Since w obeys
the congruence, `k_0=(d_0+E_0)/2^B` is an integer. Hence

\[
u=w-k_0v=(1,-E_0).
\]

For any specified pair satisfying `D+E_0 A=2^B z`, the identity

\[
(A,D)=Au+zv                                                  \tag{9}
\]

is an explicit integer combination of the weighted rows. On converting
back to original rows, each coefficient is divisible by `2^(t_i)`,
so it meets (4). The same construction can use only the four rows of
Theorem 1. It supplies no upper bound on the resulting coefficients and
no polynomial complexity claim in the ordinary source parameter.

### Corollary 1. Odd-factor saturation

If `(A,D)` belongs to `L_B` and an odd positive integer g divides both
coordinates, then `(A/g,D/g)` belongs to `L_B` as well.

**Proof.** Divide `D+E_0 A` by the odd factor g. Divisibility by `2^B`
is unchanged, and Theorem 1 puts the reduced pair back in `L_B`. Equation
(9) gives a new precision-preserving coefficient representation. The
original coefficients need not be individually divisible by g. QED.

For odd A, D is odd and their full gcd is odd. Common-factor reduction
therefore stays in the same lattice with the same guaranteed precision.
An even common factor does not have this property in general:
`(2,-2E_0+2^B)` lies in `L_B`, but division by two leaves residual
`2^(B-1)`, so the reduced pair is outside `L_B`.

## 4. Exact small-height selection problem

Keep the hypotheses of Theorem 1 and take an integer height cap H>=2.
The following two existence statements are equivalent:

1. There is an integer combination of endpoint rows with odd A, all
   coefficient precisions at least B, and reduced height
   `max(2,bitlength |A/g|,bitlength |D/g|)<=H`, where `g=gcd(|A|,|D|)`.
2. There are coprime odd integers u,v satisfying

\[
\boxed{|u|<2^H,\quad |v|<2^H,\quad
       v+E_0u\equiv0\pmod{2^B}.}                              \tag{10}
\]

**Proof.** For the first implication, reduce the pair by its odd gcd;
Corollary 1 preserves its membership and precision. The bit-length
bound is exactly the two strict size bounds. For the converse, apply
the coefficient construction (9) to `(u,v)`. Its coordinates are
already coprime and have the stated bit lengths. QED.

Equivalently, with an integer z,

\[
v=2^Bz-E_0u,\qquad
\left|\frac{E_0}{2^B}-\frac zu\right|
   =\frac{|v|}{2^B|u|},\qquad \gcd(u,z)=1.                    \tag{11}
\]

The gcd identity in (11) uses that u is odd. The integer numerator v
must remain odd and small; a small denominator alone is not sufficient.
For `H<=B-1`, the v in (10) is the unique centered residue of
`-E_0 u mod 2^B` satisfying its size bound, if such a residue exists.

In the actual prescribed source, the frozen small-combination theorem
gives the sufficient rejection threshold

\[
B\ge C H(r+2),\qquad C=1672036692832000.
\]

It applies when the selected endpoints lie at most q and have their
original guards. Thus for a fixed admissible B, putting
`H_B=floor(B/[C(r+2)])`, the precise selection target is (10) with
`H=H_B`, provided `H_B>=2`. A pair satisfying it would admit a
coefficient representation with guaranteed precision at least B, and
the frozen certificate would reject the actual source. That certificate
already treats exact zero separately using its coefficient-minimum
precision and guards; it must not be replaced by an unproved
nonvanishing assumption.

The lattice theorem supplies no pair satisfying (10). It proves that,
once the valuation-one witness is present, extra endpoint rows impose
no smaller integer row span at this fixed precision. The residue E_0
still depends on the entire incoming cofactor and the selected word.
Its equality with the prescribed source power is independent arithmetic
information. Guards, heavy charge, the ordinary parameter and the full
feasible endpoint may restrict this residue, but no implication from
those hypotheses to (10) has been established here.

The admissible precision may be chosen anywhere in `P_l<=B<=P_K`.
The minimal obtainable height can increase with B; the largest B is
not automatically the best height-to-precision comparison.

The row model tracks only the displayed coefficientwise lower bound
on precision. A sharper valuation obtained by additional cancellation
or separate source information is not ruled out, but needs its own
proof and nonzero or zero-case treatment. Four-row generation is not
a bound on coefficient sizes, a source frequency statement, or an
obstruction to all methods using further endpoint information.

## 5. Verification scope

The checker uses exact short-word rows, independent ordinary odd-step
realizations, all two-row minors, and constructive coefficient recovery.
It checks odd-factor reduction and the stated boundary failures. An
actual-base control starts the original cofactor recurrence at 13 and
retains the full prefix to anchor 207, then uses endpoints through 212.
No nonbase full source is built.
The uniform results rest on the proofs above, not on the finite tests.

The inherited definitions and certificate are in the frozen files
`research_directions/source-cofactor-relations-2026-12-08/arithmetic/ELIMINATION_LIMITATION.md`,
`research_directions/source-cofactor-relations-2026-12-08/arithmetic/SMALL_COMBINATION_CERTIFICATE.md`,
`research_directions/source-cofactor-relations-2026-12-08/dynamics/NORMALIZED_COFACTOR_POTENTIAL.md`,
and `research_directions/source-cofactor-relations-2026-12-08/strategy/BOUNDED_ODD_GCD.md`.
