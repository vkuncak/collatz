# Fresh primary-page check of the two-logarithm certificate

Date: 8 December 2026. Reviewer: the dynamics researcher, independently
of the certificate author. The root researcher also directly inspected
both primary pages. This records a fresh check of the already inherited
Yu input and its proposed specialization, not a new external theorem.

## Source and inspection record

Kunrui Yu, *Linear forms in p-adic logarithms III*, Compositio
Mathematica **91** (1994), 241–276.

Exact source URL:
<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>

The downloaded PDF has 1,762,322 bytes and SHA-256
`caea575fec7e5abb1fc7c4397cbd7a5f0f76e2b81a30aeb275b7c60ad8a1d846`.
I rendered PDF pages **2 and 3**, which are printed pages **241 and 242**,
with `pdftoppm -f 2 -l 3 -scale-to 1600 -png`, and directly inspected
both PNG images using `view_image`. Their dimensions were 1028×1600 and
1027×1600 pixels. The original PDF and rendered images remain scratch
inspection material and are not included in this component.

The web PDF text extraction omitted the displayed formulas, and the web
screenshot calls returned image placeholders. Neither was counted as
visual inspection. The inspection stated above used the actual locally
rendered images.

## Displayed introductory conditions confirmed

The ordered heights satisfy

\[
h_j\ge\max\left(h(\alpha_j),
\frac{|\operatorname{Log}\alpha_j|}{10d},\log p\right).
\]

The denominator is **10d**. The introductory estimate is

\[
\Xi<\Phi\log(dB),\quad
\Phi=22000\left(\frac{9.5(n+1)d}{\sqrt{\log p}}\right)^{2(n+1)}
(p^f-1)\prod_jh_j\log(10ndh'),
\]

with exponent maximum `B=max(|b_j|,3)`. The last-exponent refinement
replaces the default h' by `max(h_(n-1),1)` when that exponent has
minimal p-adic valuation. Principal complex arguments are used.
The displayed result permits p=2; its nonvanishing hypothesis is
essential, and it requires no multiplicative independence or added
base congruence in this application.

These are the same introductory conditions recorded in the frozen
`collatz_ordinal/parity_gap/arithmetic/SOURCES.md`. The simpler
height majorants in some later applications were stronger than the
actual principal-logarithm requirement. Treating that requirement as
the unscaled modulus would incorrectly reject some small H choices.

## Independent specialization check

For actual guarded endpoints b_i relative to anchor a, put

\[
R=L+a+2,\quad E=3^R,\quad
A=\sum_i\lambda_i3^{b_i-a},\quad D=\sum_i\lambda_iM_{b_i},
\]

where the integer A is odd. Define the certified precision using only
nonzero coefficients,

\[
B_{\rm cert}=\min_{\lambda_i\ne0}
\bigl(S_{b_i}+8+v_2(\lambda_i)\bigr).
\]

Actual terminal oddness gives `v2(AE+D)>=B_cert`, allowing infinity
at exact cancellation. Since every M_i is odd, D is odd as well.
Thus `g=gcd(A,D)>0` is odd. After reduction `A'=A/g`, `D'=D/g`,
the valuation is unchanged, and both reduced integers are nonzero odd.
Use absolute values in

\[
H=\max\{2,\operatorname{bitlength}(|A'|),
             \operatorname{bitlength}(|D'|)\}.
\]

For `AE+D!=0`, take rational bases `(3,-A'/D')` and exponents `(R,1)`.
The field and local degrees are one, the bases are dyadic units, and
the last exponent has valuation zero, which is minimal. Choose
`h_1=2`, `h_2=H`, and hence `h'=2`.

The second base has height less than `H*ln2`. Its principal logarithm
has modulus less than `H*ln2+pi<H+4<=3H`; after division by ten
this is less than H. All height, logarithm, ordering, and prime
conditions are therefore satisfied, including H=2.

The specialized coefficient is less than `K_0*H`, where

\[
K_0=22000\cdot41^6\cdot8=836018346416000.
\]

The inequalities `ln2>1/2`, `28.5*sqrt(2)<41`, and `ln40<4`
give this strict majorant. Also `a<=q<=n<=3L-2` gives `R<=4L`.
Since `L<3^(r+1)`, `ln4<2`, and `ln3<2`,
`ln R<2(r+2)`. The accepted specialization is consequently

\[
\boxed{v_2(AE+D)<2K_0H(r+2)\qquad(AE+D\ne0).}
\]

No estimate `ln R<r+2` is used.

## Exact cancellation must be handled separately

Odd A implies some coefficient lambda_i is odd, so the retained guards
give

\[
B_{\rm cert}\le U_q+8
<\frac{1297}{328}L+\frac{171}{41}<4L.
\]

The last inequality follows from `15L>1368`, valid for `L>=163`.
If `AE+D=0`, reduction gives `A'=+-1` and `D'=-A'*3^R`.
Thus `H=bitlength(3^R)>R>=L`. Such cancellation cannot satisfy the
proposed certificate threshold `B_cert>=2K_0H(r+2)`, because its
right side exceeds 4L. This excludes the zero case **under the
certificate threshold**, rather than declaring it impossible in general.

An independent exact base-source control shows why that distinction
matters. Take anchor 207 and endpoints 209, 212, and set

\[
\lambda_1=4(y_{212}-1),\qquad
\lambda_2=-(y_{209}-1)/2.
\]

The actual word `(1,1,1)` between the endpoints gives
`8(y_212-1)=27(y_209-1)+38`. Exact calculation yields

\[
A=171,\quad D=-171\cdot3^{372},\quad g=171,
\quad B_{\rm cert}=431,\quad H=590.
\]

The combination vanishes exactly despite actual guarded endpoints and
odd A. Its precision is far below the certificate threshold. This
control was computed using only the actual base source.

## Outcome and limits

The proposed conditional certificate is accepted with the explicit
nonzero-coefficient minimum, absolute bitlengths, odd-gcd reduction,
and separate exact-cancellation argument above. It remains a certificate
for a supplied small-height, sufficiently precise combination. No
theorem producing such a combination from many charged entries was
proved in this review.

The inspection concerns the introductory statement and this rational
specialization. It is not an audit of the proof of the entire paper,
an external peer review, a Lean verification, or a numerical test of
Yu's uniform theorem. It makes no new claim about the separate inherited
Rhin/actual-distinctness limitation. Finite controls and review checks
are separate from the component's primary assertion totals.
