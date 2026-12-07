# A rational-approximation exclusion for nonperiodic expanding tails

This component proves that an explicit nonperiodic, uniformly expanding
parity pattern has an **irrational 2-adic starting value**. It therefore
cannot be the complete parity itinerary of any rational 2-adic number,
in particular of any integer. The proof uses explicit rational Padé
approximants, with an exact 2-adic error and an ordinary height bound.
No transcendence theorem or conjecture about actual Collatz tails is
assumed. A finite version bounds how long a residual checkpoint can
agree with this pattern. Disagreement with a pattern does not imply
coefficient crossing or descent.

## 1. The expanding word and its exact starting value

Let `t_n` be the parity of the number of ones in the binary expansion
of `n`, starting at `n=0`. This is the Thue–Morse sequence. Replace
each zero by `A=110` and each one by `B=1110`, obtaining an infinite
binary word `W`. The separate [symbolic proof](../symbolic/SYMBOLIC.md)
shows that every prefix of `W` has at least two-thirds odd bits and
that `W` contains no fourth power of any nonempty word. Thus it is a
concrete obstruction to inferring balance merely from exclusion of
long repetitions.

For shortcut Collatz words, in time order,

\[
 F_A(x)=\frac{9x+5}{8},\qquad
 F_B(x)=\frac{27x+19}{16}.
\]

The identities `t_(2n)=t_n` and `t_(2n+1)=1-t_n` group the coded
word into pairs `AB` or `BA`. Both pairs have seven bits and five
ones, with

\[
 F_{AB}(x)=\frac{243x+287}{128},\qquad
 F_{BA}(x)=\frac{243x+251}{128}.
\tag{1}
\]

Put

\[
 \lambda=\frac{128}{243},\qquad
 P(z)=\prod_{j\ge0}(1-z^{2^j})
     =\sum_{n\ge0}(-1)^{t_n}z^n.
\tag{2}
\]

The product identity follows by choosing binary digits in the finite
product and then passing to coefficients. Both series and product
converge 2-adically when `v_2(z)>0`. Inverting the affine maps (1)
successively gives the unique 2-adic number whose parity itinerary
is `W`:

\[
 \begin{aligned}
 \xi
 &=-\frac1{243}\sum_{n\ge0}
         \bigl(269+18(-1)^{t_n}\bigr)\lambda^n\\
 &=\boxed{-\frac{269}{115}-\frac2{27}P(128/243)}.
 \end{aligned}
\tag{3}
\]

Uniqueness can also be seen without any infinite-orbit assumption:
the first `q` parity bits specify exactly one residue modulo `2^q`.
For an actual finite word `w`, length `q`, odd count `s`, and offset
`beta_w`, that residue is `-beta_w*3^(-s) mod 2^q`. The nested
residues define a unique 2-adic limit, and (3) computes it.

## 2. Padé approximants with more precision than height permits

Use the elementary rational approximant

\[
 R(z)=\frac{1-2z}{1-z}=1-\sum_{n\ge1}z^n.
\]

The first coefficients of `P` are `1,-1,-1,1`. For `n>=1`, the
coefficient of `P-R` is either zero or two, and the first nonzero
one is at degree three. Consequently, for every `v_2(z)>0`,

\[
 \boxed{v_2(P(z)-R(z))=3v_2(z)+1.}
\tag{4}
\]

Indeed, the leading term is `2z^3`; all later nonzero terms have
strictly larger valuation. This establishes both nonvanishing and
the exact error.

For `m>=0`, write `N=2^m` and set

\[
 P_m(z)=\prod_{0\le j<m}(1-z^{2^j}),\qquad
 Q_m=P_m(\lambda)R(\lambda^N).
\]

The functional equation `P(z)=P_m(z)P(z^N)`, together with the fact
that `P_m(lambda)` is a 2-adic unit, proves

\[
 \boxed{v_2(P(\lambda)-Q_m)=21N+1.}
\tag{5}
\]

Let `a=128`, `b=243`. An explicit, not necessarily reduced fraction
for this approximant is

\[
 \begin{split}
 U_m&=\left[\prod_{0\le j<m}(b^{2^j}-a^{2^j})\right]
                      (b^N-2a^N),\\
 D_m&=b^{N-1}(b^N-a^N),\qquad Q_m=U_m/D_m.
 \end{split}
\tag{6}
\]

Both numerator and denominator are odd. For `m>=1`,

\[
 0<U_m<D_m<b^{2N}.
\tag{7}
\]

To check positivity, `lambda^N<=lambda^2<1/2`, so both factors in
`Q_m=P_m(lambda)(1-2lambda^N)/(1-lambda^N)` lie strictly between
zero and one. The bound on `D_m` follows directly from (6).

**Irrationality theorem.** `P(128/243)` and the seed `xi` in (3)
do not belong to the rational numbers.

**Proof.** Suppose `P(lambda)=c/d` in lowest terms. Since it is a
2-adic unit, `d` is odd. Equation (5) makes the integer
`cD_m-dU_m` nonzero with exact valuation `21N+1`. Hence

\[
 2^{21N+1}\le |cD_m-dU_m|
               <(|c|+|d|)243^{2N}.
\]

This is impossible as `N=2^m` tends to infinity, because

\[
 2^{21}=2097152>59049=243^2.
\tag{8}
\]

Equation (3) transfers irrationality to `xi`. Thus `W` is not
the infinite parity itinerary of any integer, positive or negative.
The proof concerns rationality of a 2-adic value, not its real value
or transcendence. `square`

## 3. A family of paired-block exclusions

The same proof applies to more than this one coded word. Let `U,V`
be two nonempty binary blocks. Put

\[
 p=|U|+|V|,\qquad s=|U|_1+|V|_1,
\]

and let `beta_0,beta_1` be the offsets of `UV,VU`, respectively.
Replace the Thue–Morse bits by `U,V`, in that order. Pairing again
gives a common multiplier `3^s/2^p` and a unique 2-adic seed

\[
 \xi_{U,V}=-\frac{\beta_0+\beta_1}{2(3^s-2^p)}
          -\frac{\beta_0-\beta_1}{2\,3^s}
                  P(2^p/3^s).
\tag{9}
\]

**Paired-block theorem.** If

\[
 \beta_0\ne\beta_1,\qquad
 2^p<3^s,\qquad 2^{3p}>3^{2s},
\tag{10}
\]

then `xi_(U,V)` is irrational, and the coded word cannot be the
complete parity itinerary of a rational 2-adic number.

**Proof.** In (4)--(7), substitute `a=2^p,b=3^s`. The exact error
becomes `3pN+1`. For all sufficiently large dyadic `N`, one has
`(a/b)^N<1/2`, so the same positive height bound `U_m,D_m<b^(2N)`
holds. The last inequality in (10) contradicts rationality exactly
as in (8). The coefficient of `P` in (9) is nonzero by the first
hypothesis. `square`

These are explicit sufficient hypotheses, not a classification of
all structured or all expanding parity sequences. In terms of the
combined odd density they give
`log_3(2)<s/p<(3/2)log_3(2)`, together with the noncommuting-offset
condition. The particular blocks `110,1110` satisfy (10).

## 4. A finite overlap bound at the actual residual checkpoint

The underlying general principle is useful beyond this example.
If an integer `H` and a 2-adic seed `eta` admit a rational `a/b`,
with `b` odd, such that

\[
 v_2(\eta-a/b)=e<\infty,
 \qquad 0<|bH-a|<2^e,
\]

then their parity itineraries disagree among the first `e+1` bits.
Otherwise parity coding gives `v_2(H-eta)>=e+1`, hence
`v_2(bH-a)=e`, contrary to its nonzero ordinary size. The two
requirements are a precise rational-approximation target: finite
precision alone is not enough without the corresponding height bound.

Return to the specific word `W` in section 1 and define

\[
 L=2\cdot3^r+1,\quad
 H=\frac{3^{L+2}+c_r}{64},\qquad
 c_r=29\ (r\text{ odd}),\quad c_r=13\ (r\text{ even}).
\]

For `m>=1`, let

\[
 \xi_m=-\frac{269}{115}-\frac2{27}Q_m
       =-\frac{7263D_m+230U_m}{3105D_m}.
\]

Equation (5) gives the exact valuation

\[
 v_2(\xi-\xi_m)=21N+2.
\tag{11}
\]

**Finite-prefix theorem.** Let `N` be the least power of two with

\[
 N\ge\max\{8,(L+2)/2\}.
\tag{12}
\]

The actual tail at `H` differs from `W` among its first `21N+3`
bits. In particular, the two words differ within fewer than
`21L+45` bits.

**Proof.** If the first `21N+3` bits agreed, parity coding would give
`v_2(H-xi)>=21N+3`. Together with (11), this implies
`v_2(H-xi_m)=21N+2`. Its odd-denominator numerator is the positive
integer

\[
 I_m=3105D_mH+7263D_m+230U_m.
\]

Using (7), `H>=1`, and `H<3^(L+2)/32`, we obtain

\[
 \begin{aligned}
 0<I_m
 &< D_m(3105H+7493)\\
 &<2^{14}H\,243^{2N}
  <2^9\,3^{L+2+10N}\\
 &\le2^9\,3^{12N}
  <2^{20N+9}
  \le2^{21N+2}.
 \end{aligned}
\tag{13}
\]

The penultimate strict inequality uses `3^12<2^20`; the final
inequality holds for `N>=8`. This contradicts the required
divisibility of the positive integer `I_m` by `2^(21N+2)`.

For `r=1`, `L=7,N=8<L+2`. For all larger residual indices,
`L>=19`, and the least-power choice in (12) gives `N<L+2`.
Therefore `21N+3<21L+45`. `square`

This theorem bounds agreement with one **aperiodic** obstruction
using ordinary size and 2-adic approximation simultaneously. It does
not assert that a first mismatch makes the cumulative multiplier
smaller than one. It therefore does not prove the open odd-count
bound at `4L` or residual descent.

## 5. Checks and scope

`verify_approximants.py` independently verifies the block offsets,
the formal-product coefficients and first Padé error, exact modular
errors at increasing precision, the seed's parity guards, examples
of the general theorem, and the integer inequalities used in the
finite overlap bound. Its receipt records exact values and hashes.
The infinite results above are mathematical proofs; the finite
checks are controls of their formulas and implementations.

The promising transfer is now concrete: find similarly controlled
rational approximants for a sufficiently broad class of imbalanced
actual tails, with a proved height-versus-precision inequality.
The existence of such approximants for every possible bad tail has
not been established. The current argument excludes the stated
paired-block family only.
