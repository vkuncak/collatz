# Short returns and forced sign changes in a surviving source word

## Result and scope

This note continues the occupation criterion proved at baseline
`81b9d1d`. It retains the prescribed residual source, its original target,
the fixed critical total, the declared cut, and the central endpoint band.

An actual survivor in that band must have linearly many short returns
between shallow-slack checkpoints. These returns belong to a fixed finite
dictionary with at most 52 odd steps and 86 divisions per word. Their
coefficient multipliers are uniformly separated from one. Because the
coefficient stays between one and sixteen at every selected checkpoint,
the return sequence must contain linearly many changes between expansion
and contraction. These are proved necessary conditions for a survivor,
and hence new sufficient exclusion criteria if a contrary source-dependent
upper bound can be established.

Neither that upper bound nor uniform residual descent is proved here.
The dictionary consists of return words; it does not supply the fixed-prime
smoothness needed by the existing phase-unit theorem. A direct source
cylinder check of a short return at a shallow checkpoint still involves
linearly many source bits. This note makes those limits explicit.

## 1. Exact hypotheses and the selected checkpoints

Use the notation and every feasibility hypothesis of
[`AGGREGATE_LOSS_CALIBRATION.md`](../source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md).
In particular,

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,
\quad N=2^L-1,\quad z=(3^{L+2}+13)/128,\\
p=16,\quad t=S_p=51,\quad n=\lfloor17L/8\rfloor,
\quad s=U_n,\quad m=n-p,\\
q=p+\lfloor3m/4\rfloor,\quad
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad\kappa=\log_2 3.
\end{gathered}
\]

The actual odd states satisfy `2^(a_i)y_i=3y_(i-1)+1`, with
`y_0=z`, `S_i=sum_(h=1)^i a_h`, and positive exact valuations `a_i`.
The original coefficient and slack are

\[
\Gamma_i=3^{L+i+2}/2^{L+7+S_i}
 =2^{\delta_i+\theta_i},\quad
\delta_i=U_i-S_i,\quad
\theta_i=\{(L+i+2)\kappa\}\in(0,1).
\]

Assume the actual prefix remains feasible through `q`: all original
barriers hold, including `Gamma_0>1`. Define the ordered shallow visit set

\[
p<i_1<\cdots<i_E\le q,\qquad \delta_{i_h}\le3.
\]

Every selected coefficient is in `(1,16)`, and every selected actual
state lies in `[N,17N)`. If the strict aggregate-loss test fails while
feasible, the earlier theorem gives

\[
E\ge a m-b,\qquad
a=\frac{180677}{9000000},\quad
b=\frac{66073559}{3000000}.                         \tag{1}
\]

In particular (1) is necessary for an actual full critical-total word
ending in the original central band. That band retains `k=9`,
`a_band=1+Lambda`, `c_band=62 Gamma/3`, `W=A-c_band-a_band>0`, and

\[
a_{\rm band}+W/3\le Y-\Lambda x\le a_{\rm band}+2W/3,
\]

with its original oddness, residue, source, and guard hypotheses. No
suffix is fixed in the aggregate loss. In what follows the constants
`a,b` in (1) are occupation constants, not valuations or band endpoints.

## 2. A fixed finite return dictionary

For consecutive selected visits define

\[
d_h=i_{h+1}-i_h,\quad
w_h=S_{i_{h+1}}-S_{i_h},\quad
\rho_h=3^{d_h}/2^{w_h}.
\]

These are actual return words in the trajectory from the prescribed `z`.
Their full intermediate original-target guards are inherited from the
retained actual prefix. Exact coefficient transport gives

\[
\rho_h=\Gamma_{i_{h+1}}/\Gamma_{i_h},\qquad
1/16<\rho_h<16.                                      \tag{2}
\]

In particular `rho_h` is never one. For `K_d=floor(d*kappa)`, the
integer total obeys

\[
\max(d_h,K_{d_h}-3)\le w_h\le K_{d_h}+4.              \tag{3}
\]

Indeed (2) gives `-4<d_h*kappa-w_h<4`, and `d_h*kappa` is not an
integer. The additional lower bound `w_h>=d_h` is positivity of the
individual valuations. Equivalently, (3) follows from
`w_h=U_(i_(h+1))-U_(i_h)+delta_(i_h)-delta_(i_(h+1))`.

Call a return **short** if `d_h<=52`, and let `G` be their count.
Every short return has `w_h<=86`, since `floor(52*kappa)=82`.
It therefore belongs to the fixed dictionary

\[
\mathcal D_{52}=\{(a_1,\ldots,a_d):1\le d\le52,
\ a_i\ge1,\ \max(d,K_d-3)\le\textstyle\sum_i a_i\le K_d+4\}.
\tag{4}
\]

There are fewer than `2^86` words in this dictionary: all positive
compositions with total at most 86 already number `2^86-1`.
The word's actualness still uses its complete source class modulo
`2^(w+1)`, including terminal oddness. Membership in (4) alone does not
establish actualness from a particular checkpoint.

The dictionary has bounded rational data. For a length-`d`, total-`w`
word, its ordered numerator `B` satisfies

\[
0<B<3^d2^{w-d}.
\tag{5}
\]

To see this, its interior cumulative sums satisfy `S_i<=w-d+i`.
Replacing them by these maxima gives

\[
B\le3^{d-1}+2^{w-d+1}(3^{d-1}-2^{d-1})
 \le3^d2^{w-d}-2^w<3^d2^{w-d}.
\]

For (4), `w-d<=34` and `3^52<2^83`, so `B<2^117`. Also
`|3^d-2^w|<2^86`. Thus all reduced centers

\[
c_B=B/(3^d-2^w)
\]

have uniformly bounded numerators and denominators. Expanding returns
have `c_B>=1`: positivity gives `S_i>=i`, hence
`B>=3^d-2^d>=3^d-2^w` because `w>=d`. Contracting returns have
`c_B<0`. The latter are outside
the positive-center convention of the existing phase-dictionary theorem.
Finiteness of these rational data will not be confused with smoothness
of their shifts at an actual state.

## 3. Linearly many short returns

Put `D_cut=q-p=floor(3m/4)`. When there are at least two selected
visits, their total span is at most `D_cut-1`. Each nonshort gap consumes
at least 53 odd steps. Consequently

\[
G\ge E-1-\left\lfloor\frac{D_{\rm cut}-1}{53}\right\rfloor.
\tag{6}
\]

The resulting weak lower bound remains valid when `E` is zero or one.
Combining (1), (6), and `D_cut<=3m/4` gives

\[
\boxed{\quad
G\ge\beta m-C,\qquad
\beta=\frac{2825881}{477000000},\quad
C=\frac{69073559}{3000000}.
\quad}                                                   \tag{7}
\]

Here `beta=a-3/212>0` and `C=b+1`. For an integer lower bound define

\[
g_*(m)=\max(0,\lceil\beta m-C\rceil).
\tag{8}
\]

No single common return word is forced by this counting statement.

## 4. Exact separation of short-return multipliers

For every `1<=d<=52` and every integer `w`,

\[
\boxed{\quad |d\kappa-w|>1/61.\quad}                  \tag{9}
\]

**Finite arithmetic proof.** Set `K_d=bit_length(3^d)-1`. The following
52 pairs of exact integer comparisons hold:

\[
2^{61K_d+1}<3^{61d}<2^{61(K_d+1)-1}
 \qquad(1\le d\le52).                                \tag{10}
\]

They are fully specified finite premises, recomputed in
`verify_returns.py` using integer powers. Taking base-two logarithms
puts `d*kappa` more than `1/61` from both neighboring integers `K_d`
and `K_d+1`. Every other integer is farther away. This proves (9).
No floating-point logarithm enters this certificate.

The restriction to 52 matters: `53*kappa-84` is smaller than `1/61`.
The verifier includes that boundary control so the range cannot be
silently enlarged. The chosen dictionary is sufficient for (7); no
optimal dictionary or separation constant is asserted.

## 5. Linear changes between expansion and contraction

For all return gaps, short or long, let

\[
\ell_h=\log_2\rho_h=d_h\kappa-w_h\in(-4,4)\setminus\{0\}.
\]

A return is expanding when `ell_h>0` and contracting when `ell_h<0`.
Let `P` and `M` be their respective counts in the entire consecutive
visit sequence. Let `V` count changes of sign between consecutive return
gaps; if there are no return gaps, set `P=M=V=0`.

### Theorem 1: both signs occur linearly often

Under (1),

\[
\boxed{\quad
P,M\ge\max\left(0,
 \left\lceil\frac{g_*(m)-244}{245}\right\rceil\right).
\quad}                                                   \tag{11}
\]

In particular the weaker unrounded bound for each sign is

\[
\frac{2825881}{116865000000}m
 -\frac{801073559}{735000000}.
\tag{12}
\]

**Proof.** The sum of all increments telescopes to
`log_2(Gamma_(i_E)/Gamma_(i_1))`, whose absolute value is less than
four. At least `G-M` short returns are expanding, and each contributes
more than `1/61`. Every negative increment has magnitude less than four.
Using weak inequalities to cover empty sequences,

\[
4\ge\sum_h\ell_h
 \ge(G-M)/61-4M.
\]

Thus `M>=(G-244)/245`. Negating all increments proves the same lower
bound for `P`. Substitute (7)--(8), and retain integer rounding, to
obtain (11)--(12). QED.

### Theorem 2: linearly many sign changes

Under (1),

\[
\boxed{\quad
V\ge\max\left(0,
 \left\lceil\frac{g_*(m)}{243}\right\rceil-1\right).
\quad}                                                   \tag{13}
\]

**Proof.** Partition the nonempty return sequence into maximal runs
having the same sign. During each positive run the logarithmic
coefficient increases, and during each negative run it decreases.
Every endpoint remains in `(0,4)` after taking `log_2(Gamma)`, so the
total absolute change during one such run is less than four.

Every short gap in the run contributes absolute change greater than
`1/61`; any long gap of the same sign only adds to it. Therefore one
sign run can contain at most 243 short gaps. If `R` is the number of
nonempty sign runs, `G<=243R`. For a nonempty return sequence,
`V=R-1`; the empty case satisfies the displayed maximum with zero.
Substitute `G>=g_*(m)` to prove (13). QED.

This is an order restriction, stronger than merely saying that both
expansion and contraction occur. It needs no assumption that the states
are distinct. It also allows long excursions between shallow visits.

### Transfer to the original exclusion problem

For a feasible actual prefix, a source-dependent upper bound violating
any of (7), (11), or (13) contradicts (1). The strict aggregate-loss test
then succeeds and excludes the entire declared no-suffix central band.
This transfers the new short-return and sign-change targets directly
to the existing endpoint exclusion. Such a source-dependent upper bound
is not established here.

## 6. A short return does not eliminate the source-precision cost

Let a return start at a shallow checkpoint `i>p`. Write

\[
T_i=S_i-51.
\]

If the complete actual word between the certified prefix endpoint `x_j`
and this checkpoint is specified, appending a specified return of total
`w` gives a positive valuation word of total `T_i+w`. The rescaled
source-isometry theorem from
[`FINITE_DECODER_OBSTRUCTION.md`](../source-contract-tests-2026-12-08/FINITE_DECODER_OBSTRUCTION.md)
says exactly that this complete word occupies one parameter class

\[
j\pmod{2^{T_i+w}}.
\tag{14}
\]

Equivalently, the full word from `z` requires its source congruence modulo
`2^(S_i+w+1)`, or the original parameter class modulo
`2^(S_i+w+3)`. The extra source bit supplies terminal oddness.

At a shallow checkpoint,

\[
\begin{aligned}
T_i&\ge\lfloor(L+i+2)\kappa\rfloor-L-61\\
&\ge\frac{L-65}{2},
\end{aligned}
\tag{15}
\]

because `i>=17`, `kappa>3/2`, and `L` is odd. Thus even though a
short return has `w<=86`, a direct complete-word cylinder test at its
actual location uses at least `(L-65)/2+w` parameter bits in (14).

This is an exact precision accounting for the specified complete-word
congruence. It is **not** an information-theoretic lower bound for every
possible arithmetic proof. A new symbolic source argument could avoid
decoding the preceding word. Finiteness of the local return dictionary
does not itself provide such an argument.

## 7. Why the existing unit and repetition results do not finish the proof

The relevant existing results were checked in
`phase-dictionary-units/FINITE_CENTER_ESCAPE.md`,
`phase-dictionary-units/RESET_BUDGET_AND_SOURCE_HEIGHT.md`,
`research_report/sections/parity_gap.tex`, and
`structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md`.

The phase-unit theorem requires actual covered states: for a fixed
dictionary of rational centers and a fixed finite prime set, the shifted
integer numerator at each covered state must be supported on that prime
set. A finite list of return words gives finitely many affine maps and
rational centers, but it places no such restriction on the prime factors
of the state-dependent shifted numerators. Their sizes still grow with
the original source and target. Moreover contracting returns have the
opposite center sign from that theorem's positive-center convention.

The unit theorem counts **distinct** labeled nondegenerate transitions;
the present visit and sign counts need not be distinct. Neither its
smoothness hypothesis nor its distinctness hypothesis can be supplied by
simply counting words in (4). Even wholly covered path-length bounds of
order `log(source)` with enormous constants would not contradict the
present linear-in-`L` horizon without an additional comparison of those
constants.

The effective repetition estimates restrict long repetitions and charge
the height of the preceding prefix. Dense returns do not force such a
repetition. The new result actually forces many alternations of sign.
A word over a fixed finite dictionary may have linearly many changes,
so finite alphabet size supplies no fixed-block compression. Counting
the return dictionary as a fixed number of repeated blocks would discard
the order and the growing number of occurrences.

The companion actual counterfamily shows that dense visits near the same
Mersenne target can coexist with escape from every shift in any fixed
center/prime dictionary when the starting source is allowed to vary.
It is explicitly not a member of the prescribed residual source family.
Therefore the needed next estimate must use additional arithmetic of that
prescribed source. These observations delimit the proposed route; they
do not refute the remaining source-dependent occupation or sign-change
upper bounds.

## Verification

Run from the repository root:

```sh
python research_directions/occupation-and-switch-extensions-2026-12-08/verify_returns.py
```

The new receipt records the 52 exact separation comparisons, the failing
53rd boundary, the rational count constants, exhaustive small gap-count
and numerator-height controls, and the actual shallow returns before
the already recorded `r=4` descent. The latter are six visits with return
signs `+,+,-,-,+`; they are a finite control, not a survivor through the
fixed objective. No historical research suite or Lean replay is claimed.
