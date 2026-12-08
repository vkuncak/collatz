# A sufficient small-combination certificate

Date: 8 December 2026. This is a new application of the audited introductory
bound of Yu (1994); it does not change the frozen theorem or assert a new
logarithmic-form estimate.

**Outcome.** A combination retaining the source power cannot have both the
specified large dyadic precision and the specified small reduced height.
The criterion below includes a proof excluding the zero-expression case
under its threshold. There is still no theorem producing such a combination
from heavy actual charge, so the source-weight upper bound remains open.

## 1. Retained source and selected endpoints

Keep the prescribed source and its original odd-step convention:

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
z=(3^{L+2}+13)/128,\quad N=2^L-1.
\]

The shortcut clock begins at `2z`; odd checkpoint `y_i` has time `1+S_i`.
The actual prefix extends the certified word

\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad p=16,\quad S_p=51.
\]

Use the unchanged horizon and exposed cut

\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d,
\]
\[
U_i=\lfloor(L+i+2)\log_2 3\rfloor-L-7.
\]

Choose an anchor and finitely many selected endpoints
`p<=a<=b_i<=q`. Only the selected guards `S_(b_i)<=U_(b_i)` are needed
below; the full retained guarded contract implies them. No guard at
`q+1`, full feasible endpoint, shallow-entry hypothesis or charged-block
condition is inferred from this selection. The statement can therefore
be applied to charged endpoints without asserting that charge forces
the certificate.

Retain the whole incoming prefix in

\[
C_0=13,\qquad C_{i+1}=3C_i+2^{S_i+7},\qquad
M_i=C_i-2^{S_i+7},
\]
\[
y_i=\frac{3^{L+i+2}+C_i}{2^{S_i+7}},\qquad
R=L+a+2,\quad E=3^R,\quad \alpha_i=3^{b_i-a}.
\]

Every `C_i` and `M_i` is odd. Actual terminal oddness gives

\[
\alpha_iE+M_{b_i}
=2^{S_{b_i}+7}(y_{b_i}-1)
\equiv0\pmod{2^{S_{b_i}+8}}.                         \tag{1}
\]

This is the exact full-prefix source congruence from
[the elimination note](ELIMINATION_LIMITATION.md), including its terminal
oddness bit. It is not an independent congruence for each endpoint.

For integer coefficients `lambda_i`, define

\[
A=\sum_i\lambda_i\alpha_i,\qquad
D=\sum_i\lambda_iM_{b_i}.
\]

Assume `A` is odd. Then `D` is odd too, since every `alpha_i` and `M_(b_i)`
is odd. In particular neither is zero. Put

\[
g=\gcd(|A|,|D|),\quad A'=A/g,\quad D'=D/g,
\]
\[
B=\min_{\lambda_i\ne0}
       \bigl(S_{b_i}+8+v_2(\lambda_i)\bigr),\qquad
H=\max\{2,\operatorname{bitlength}|A'|,
                    \operatorname{bitlength}|D'|\}.             \tag{2}
\]

Here the bit length of a positive integer `t` is the unique integer `h`
such that `2^(h-1)<=t<2^h`. The zero coefficients are omitted from the
minimum; `A` odd ensures that this minimum is over a nonempty set.
The number `B` is a **guaranteed lower bound** for the dyadic valuation
of the combined expression, not an assertion that the valuation is
exactly `B`. Equation (1) gives

\[
2^B\mid AE+D.                                                   \tag{3}
\]

The common factor `g` is odd, so reducing the rational target does not
lose any dyadic precision. The coefficients may use separate source
information, including numerical cancellation. Their resulting reduced
height is measured by `H`; the formal-independence restriction of the
identity-only elimination limitation is not imposed here.

## 2. The signed two-logarithm specialization

Set

\[
K_0=22000\cdot41^6\cdot8=836018346416000.
\]

### Proposition 1. Nonzero combination bound

With the definitions above, if `AE+D!=0`, then

\[
\boxed{
 B\le v_2(AE+D)<K_0H\log R<2K_0H(r+2).
}                                                               \tag{4}
\]

All logarithms in this section are natural logarithms.

**Proof.** Apply the introductory theorem on printed pp. 241--242 of
Kunrui Yu, *Linear forms in p-adic logarithms III*, Compositio Mathematica
91 (1994), to

\[
(\beta_1,\beta_2)=(3,-A'/D'),\qquad (c_1,c_2)=(R,1).
\]

The notation `beta,c` avoids confusing Yu's bases and exponents with
the selected word coefficients. Every hypothesis of the audited
specialization is as follows.

| Yu input | Present substitution and justification |
|---|---|
| Number field and local data | The field is the rationals; global degree, ramification index and residue degree are all one. |
| Prime and number of bases | Prime two, two bases. |
| Nonzero algebraic bases | `3` and `-A'/D'` are nonzero rational dyadic units, because `A'` and `D'` are odd. Either rational sign is allowed. |
| Integral exponents, not all zero | `(R,1)`, with `R>=L+2>=165`. |
| Powered product is not one | This is exactly the hypothesis `AE+D!=0`. |
| Ordered allowed heights | Choose `h_1=2`, `h_2=H>=2`; the logarithmic height, principal logarithm divided by ten, and `log 2` are all bounded as proved below. |
| Exponent maximum | Yu's exponent parameter is `max(R,1,3)=R`. It is unrelated to the dyadic precision called `B` in (2). |
| Refined last height | The last exponent is one, whose two-adic valuation zero is minimal; thus the allowed refinement is `h'=max(h_1,1)=2`. |

The theorem does not require multiplicative independence or extra
congruence conditions on these bases. In particular a base equal to
`1` or `-1` is allowed when the powered product is not one.

For the first base, its logarithmic height and principal logarithm are
`log 3<2`. For the second, set `T=max(|A'|,|D'|)`. Reduction gives

\[
h(-A'/D')=\log T<H\log2<H.
\]

The principal logarithm obeys

\[
|\operatorname{Log}(-A'/D')|
\le |\log|A'/D'||+\pi
\le\log T+\pi
<H\log2+\pi<H+4\le3H.
\]

After division by ten this is strictly below `H`, as Yu requires.
This division by ten is essential to the stated height choice for
small `H`. Also `log 2<1<H`, and the heights are ordered.

Writing `Xi` for Yu's two-adic valuation, the odd denominators and
odd common factor give exactly

\[
\begin{aligned}
\Xi
 &=v_2\bigl(3^R(-A'/D')-1\bigr)\\
 &=v_2(A'3^R+D')=v_2(A3^R+D).
\end{aligned}
\]

The resulting coefficient is

\[
\Phi=22000\left(\frac{28.5}{\sqrt{\log2}}\right)^6
                    2H\log40<K_0H.
\]

Indeed `log 2>1/2`, `28.5*sqrt(2)<41`, and `log 40<4`.
The first follows by integrating `1/t>1/2` on `1<=t<2`; the middle
comparison is `3249/2<1681`; the last follows, for example, from a
finite positive partial sum for `exp(4)>40`. Thus the audited Yu bound
is `Xi<Phi log R<K_0 H log R`.

Finally, since `a<=q<=n<=17L/8` and `L=2*3^r+1`,

\[
R=L+a+2\le\frac{25L+16}{8}
 =\frac{50\cdot3^r+41}{8}<9\cdot3^r=3^{r+2}.
\]

The strict comparison follows from `41<22*3^r`, valid for `r>=4`.
Therefore `log R<(r+2)log 3<2(r+2)`. Combining this with (3) proves
(4). QED.

## 3. Excluding the zero expression under the certificate threshold

Actualness and odd `A` alone do not imply `AE+D!=0`; Section 4 gives an
actual example. The guard and horizon control handle that exception.

### Lemma 2. Precision cap and zero-case height

Under the hypotheses of Section 1,

\[
B<4L.                                                          \tag{5}
\]

If `AE+D=0`, then `H>R>=L` and consequently

\[
B<2K_0H(r+2).                                                  \tag{6}
\]

**Proof.** Since `A` is odd and each `alpha_i` is odd, some nonzero
coefficient `lambda_i` is odd. Its valuation in (2) is zero. The guard
at that selected endpoint and monotonicity of `U_i` give

\[
B\le S_{b_i}+8\le U_{b_i}+8\le U_q+8.
\]

The inherited rational bound `log_2 3<65/41` follows from the exact
integer comparison `3^41<2^65`. Using `q<=17L/8`,

\[
U_q+8<\frac{65}{41}\left(\frac{25L}{8}+2\right)-L+1
 =\frac{1297}{328}L+\frac{171}{41}<4L.
\]

The last difference is `(15L-1368)/328>0` for `L>=163`.
This proves (5).

If the expression is zero, `D=-A3^R` and `g=|A|`. Thus the absolute
reduced numerator is one and the absolute reduced denominator is
`3^R`. Since `3^R>2^R`, its bit length is greater than `R`. It follows
that `H>R>=L`. As `K_0>=1` and `r+2>=6`,
`2K_0H(r+2)>4L>B`, proving (6). QED.

### Theorem 3. A sufficient actual-source rejection certificate

Every actual prefix and integer coefficient vector satisfying Section 1
obey

\[
\boxed{B<2K_0H(r+2).}                                          \tag{7}
\]

Equivalently, a specified prefix with the retained source, horizon,
selected guards and an integer combination with odd `A` satisfying

\[
\boxed{B\ge 1672036692832000\,H(r+2)}                           \tag{8}
\]

cannot be an actual source prefix.

**Proof.** If the combined expression is nonzero, use Proposition 1.
If it is zero, use Lemma 2. These two cases exhaust the possibilities.
QED.

The certificate requires the full selected row data, the integer
coefficients, the odd value `A`, exact common-factor reduction, and the
precision in (2). It does not require a separate test of an astronomical
power to rule out the zero expression. Equation (8) alone excludes
that exception under the selected guards. Numerical cancellation that
lowers `D` is permitted, but any growth in the reduced numerator or any
loss of precision must be retained.

## 4. Exact controls and the remaining research obligation

For the actual base source `j=0,r=4,L=163`, take `a=207`, with endpoints
`b_1=209,b_2=212`. Their complete relative word is `(2,3,1,1,1)`.
The latter `(1,1,1)` gives

\[
8(y_{212}-1)=27(y_{209}-1)+38.
\]

The integer coefficients

\[
\lambda_1=4(y_{212}-1),\qquad
\lambda_2=-(y_{209}-1)/2
\]

therefore satisfy

\[
A=9\lambda_1+243\lambda_2=171,\qquad
D=-171\cdot3^{372},\qquad AE+D=0.
\]

Both selected endpoints are guarded. Exact evaluation gives
`g=171`, `B=431` and `H=590`. The reduced pair is `(1,-3^372)`, so
the certificate threshold fails, as it must. This is a direct example
showing why Proposition 1 needs its nonzero hypothesis and why the
separate height argument in Lemma 2 is necessary.

The accompanying checker reconstructs only this manageable base
trajectory and performs signed rational-reduction and congruence controls.
It also verifies the integer constants and rational horizon comparisons.
These finite checks do not establish Yu's theorem, the uniform proofs
above, a nonbase full trajectory, or a charge upper bound.

The unresolved positive step is now explicit: derive a combination
satisfying (8) from excessive cutoff-nine charge on an actual guarded
prefix that admits the full retained feasible endpoint. The current
sufficient source budget is `W_(<=9)<=2100m` (or `48 B_(<=9)<=m`),
under the contract of the frozen general-cutoff proof. Neither the
cofactor lattice nor this logarithmic obstruction establishes that
heavy charge produces a sufficiently small reduced height. An equivalent
congruence reformulation, a large individual cofactor, or many dependent
endpoint congruences does not supply that missing existence argument.

## 5. Primary-source provenance

Primary source: Kunrui Yu, *Linear forms in p-adic logarithms III*,
Compositio Mathematica 91 (1994), 241--276, introductory theorem on
printed pp. 241--242:

<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>

The exact specialization was already audited in the frozen files
`collatz_ordinal/parity_gap/arithmetic/SOURCES.md` and
`collatz_ordinal/parity_gap/arithmetic/RESULTS.md`, Section 2. They are
bound by the new receipt. For this checkpoint, the lead and the separate
dynamics reviewer directly inspected rendered images of printed
pp. 241--242 from the downloaded primary PDF on 8 December 2026.
The PDF has 1,762,322 bytes and SHA-256
`caea575fec7e5abb1fc7c4397cbd7a5f0f76e2b81a30aeb275b7c60ad8a1d846`.
Their focused primary-source record is
[the Yu review](../review/YU_PRIMARY_CHECK.md).

The arithmetic author also reopened the primary text; the web screenshot
connector supplied placeholders rather than viewable images in that
attempt. That attempt is not counted as a fresh visual inspection.
The hypothesis substitution, signed height bounds, integer majorant,
nonzero treatment and zero-case lemma are proved explicitly above.
