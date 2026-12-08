# Actual constant-slack residence and carry bounds

Date: 8 December 2026. Parent main:
4a8096f4d986e6d04879616b3adec24a1005d384, after merged PR #32.

## Result and scope

A prescribed-source actual guarded trajectory cannot remain at one fixed
slack level for arbitrarily long within the retained horizon. For a level
\(\sigma\ge0\), the explicit residence bound proved below is
\[
\boxed{v\le 2\left\lceil\frac{12(L+\sigma)}{19}\right\rceil+1.}
\tag{1}
\]
Here \(v\) counts consecutive visits, not transitions. The same result
bounds the carry accumulated in that interval, with the original
coefficient normalization retained.

The bound excludes the entire long slack-one tail in the frozen bounded
formal ramp construction, even after an arbitrary protected actual prefix.
This is an actual class exclusion. It does not bound all later carry,
the first stopping overshoot, or the number of subsequent slack changes.
In particular it does not prove \(e_{q+1}-e_{p+1}\le m/60\).

The proof combines inherited actual distinctness and affine divisibility
with the small factor count of a mechanical word. This is a new
arbitrary-interval, arbitrary-level application and an explicit transfer
to the delayed ramp, not a claim of a new general word-complexity method.

## 1. Fixed source, horizon, and dependencies

Retain
\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,
\]
\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\qquad
p=16,\quad S_p=51,
\]
\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d.
\]
The actual odd checkpoints start at \(y_0=z\), with
\(2^{a_{i+1}}y_{i+1}=3y_i+1\) and \(S_i=\sum_{j=1}^i a_j\).
The shortcut clock still starts at \(2z\); \(y_i\) is at time \(1+S_i\).

Use
\[
\begin{split}
\kappa&=\log_2 3,\qquad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\\
\delta_i&=U_i-S_i,\qquad
\theta_i=\{(L+i+2)\kappa\},\qquad f_i=2^{-\theta_i},\\
\Gamma_i&=\frac{3^{L+i+2}}{2^{L+7+S_i}}
=2^{\delta_i+\theta_i},\\
C_0&=13,\quad C_{i+1}=3C_i+2^{S_i+7},\qquad
e_i=\frac{2^LC_i}{3^{L+i+2}}.
\end{split}
\tag{2}
\]
The identities \(y_i=\Gamma_i(2^L+e_i)\) and
\(e_{i+1}-e_i=1/(3\Gamma_i)\) retain the original target \(N\).
No coefficient is reset at the beginning of an interval.

Assume actual original-target guards through whatever last index
\(b\le n\) is used. By the retained guard/barrier equivalence this
includes \(S_i\le U_i\). The inherited order theorem,
[ORDER_RIGIDITY_AND_RETURNS.md](../../source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md),
Corollary 2.1, then makes all checkpoints through \(b\) distinct.
It uses the previously attributed logarithmic-form separation; this note
does not re-audit or strengthen that external estimate.

For every interval of \(v\) phase weights, the
[frozen phase estimate](../../switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md) is
\[
\sum f_i\le\beta v+\frac35,\qquad \beta=\frac{36341}{50000}.
\tag{3}
\]
The complete feasibility, critical-total, endpoint arithmetic, and
central-band conditions remain required whenever an endpoint-class
conclusion is made. The residence theorem itself requires only the
actual guarded prefix; it does not assume its future total or endpoint.

## 2. A level strip and two elementary word facts

### Lemma 1. A uniform strip diameter

Let \(E_*=1+n/3\). On a guarded prefix through \(b\le n\),
\[
0<e_i<E_*<L+1\qquad(0\le i\le b).
\tag{4}
\]
All checkpoints at the same nonnegative integer level \(\sigma\) lie
in an interval of diameter strictly less than
\[
W_\sigma=2^\sigma(2^L+2E_*)<2^{L+\sigma+1}.
\tag{5}
\]

**Proof.** The exact source gives
\(e_0=(13/9)(2/3)^L\le26/27<1\). Each guarded increment is less than
\(1/3\), so \(e_i<1+i/3\le E_*\). Since \(n\le17L/8\),
\(E_*<L+1\). At slack \(\sigma\), the coefficient lies strictly
between \(2^\sigma\) and \(2^{\sigma+1}\). Thus
\[
2^{L+\sigma}<y_i<2^{\sigma+1}(2^L+E_*).
\]
Subtract the endpoints. The inequality \(2L+2<2^L\), valid for
\(L\ge4\), gives the last comparison in (5). QED.

### Lemma 2. Mechanical factor count

For every \(k\ge1\), the barrier increments
\[
w_i=U_i-U_{i-1}
\]
have at most \(k+1\) different factors of length \(k\), over all
starting indices.

**Proof.** For an intercept \(x\in[0,1)\), such a factor is
\[
\bigl(\lfloor x+h\kappa\rfloor-\lfloor x+(h-1)\kappa\rfloor\bigr)_{h=1}^k.
\]
Its cumulative sums change only at the \(k\) points
\(\{-h\kappa\}\), \(1\le h\le k\). They are distinct because
\(\kappa\) is irrational. These points partition \([0,1)\) into
\(k+1\) intervals on which the factor is constant; each cut has the
factor immediately to its right, so it creates no extra isolated word.
All factors in the actual barrier sequence arise from such intercepts.
QED.

This elementary fact is already recorded in
[background_words.tex](../../../research_report/sections/background_words.tex), Proposition
bgwords:mechanical. Its proof is included to make the finite constants
and the interpretation of factors explicit.

### Lemma 3. Equal past words give doubled ternary divisibility

If two actual occurrences of the same positive valuation word of length
\(k\) end at odd states \(Y,\widetilde Y\), then
\[
\boxed{2\cdot3^k\mid Y-\widetilde Y.}
\tag{6}
\]

**Proof.** If the word has total valuation \(w\) and ordered numerator
\(B\), its two occurrences satisfy
\[
2^wY=3^kX+B,\qquad 2^w\widetilde Y=3^k\widetilde X+B.
\]
Subtract and cancel \(2^w\) modulo \(3^k\). Since the two endpoints
are odd, their difference is also even. QED.

The ternary part is the inherited equal-past-word lemma in
[SOURCE_PRECISION_AND_LONG_WINDOWS.md](../../source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md).
Retaining endpoint oddness supplies the extra factor two.

## 3. Actual residence upper bound

### Theorem 4. A constant level cannot persist beyond the height scale

Suppose the actual prefix is guarded through \(b\le n\), and the interval
of indices
\[
a,a+1,\ldots,b,\qquad p\le a\le b\le n
\]
has constant slack \(\delta_i=\sigma\), where \(\sigma\) is a
nonnegative integer. Let \(v=b-a+1\). For any integer \(k\ge1\) with
\[
2\cdot3^k\ge W_\sigma,
\tag{7}
\]
one has
\[
\boxed{v\le2k+1.}
\tag{8}
\]
In particular (1) holds, with
\[
k_\sigma=\left\lceil\frac{12(L+\sigma)}{19}\right\rceil.
\tag{9}
\]

**Proof.** If \(v\le k\), (8) is immediate. Otherwise consider the
\(v-k\) states with indices \(a+k,\ldots,b\). Each has a preceding
word of \(k\) valuations entirely inside the constant-level interval.
On that word
\[
a_i=S_i-S_{i-1}=U_i-U_{i-1}=w_i.
\]
There are at most \(k+1\) possible words by Lemma 2. If two endpoints
had the same word, (6) would make their difference divisible by
\(2\cdot3^k\ge W_\sigma\). Lemma 1 makes its absolute value strictly
less than \(W_\sigma\). They would coincide, contradicting the inherited
actual distinctness. Therefore \(v-k\le k+1\), proving (8).

The exact integer comparison \(3^{12}>2^{19}\) gives
\(3^{k_\sigma}>2^{L+\sigma}\). Equation (5) then makes (7) hold.
No numerical logarithm is needed for this explicit choice. QED.

If a trajectory enters level \(\sigma\) at index \(a\), guards continue,
and \(a+2k_\sigma+1\le n\), it must have changed slack by that latter
index. This is a residence deadline within the declared horizon,
not a conclusion that the change is a descent or a favorable reset.

### Corollary 4.1. Carry accumulated during constant residence

Under Theorem 4,
\[
\boxed{
e_{b+1}-e_a
=\frac1{3\cdot2^\sigma}\sum_{i=a}^b f_i
\le\frac{\beta v+3/5}{3\cdot2^\sigma}
\le\frac{\beta(2k+1)+3/5}{3\cdot2^\sigma}.}
\tag{10}
\]
The final carry \(e_{b+1}\) uses the coefficient at \(b\);
no guard at state \(b+1\) is asserted merely from this indexing.

For an interval beginning at the actual adaptive stop
\[
\tau=\min\{i>p:S_i>U_p\},
\]
the [previous stopped-carry theorem](../../source-carry-upper-bound-2026-12-08/precision/PRECISION_STOPPED_CARRY.md)
gives the further actual estimate
\[
e_{b+1}-e_{p+1}
<
2^{-H_{\rm early}}
+\frac{\beta(2k+1)+3/5}{3\cdot2^\sigma},
\tag{11}
\]
provided the interval \(\tau,\ldots,b\) has that constant slack and
the guards through \(b\) hold. Here \(H_{\rm early}\) is the inherited
source window. Formula (11) adds the actual incoming carry; it does not
restart the normalization at \(\tau\).

**Proof.** At constant slack, \(\Gamma_i^{-1}=2^{-\sigma}f_i\).
Sum the exact carry identity and use (3), then (8).
Add \(e_\tau-e_{p+1}<2^{-H_{\rm early}}\) for (11). QED.

The bound in (10) has the leading size
\(\frac{8\beta}{19\,2^\sigma}L\) with the explicit choice (9).
At level one this is about \(0.072007m\), still above \(m/60\).
Thus the residence bound has a concrete positive carry conclusion,
but it does not by itself supply the desired upper bound even for every
shorter slack-one segment.

## 4. The same dictionary is shared across disjoint visits

### Theorem 5. A collection of constant-level intervals

Let \(R\ge1\) disjoint intervals in one actual guarded prefix have the
same constant level \(\sigma\) and lengths \(v_1,\ldots,v_R\).
For any \(k\) satisfying (7),
\[
\boxed{\sum_{j=1}^R(v_j-k)_+\le k+1.}
\tag{12}
\]
Consequently
\[
\sum_{j=1}^R v_j\le(R+1)k+1,
\tag{13}
\]
and the sum of their carry contributions is at most
\[
\boxed{
\frac{\beta((R+1)k+1)+3R/5}{3\cdot2^\sigma}.}
\tag{14}
\]

**Proof.** Each interval contributes exactly \((v_j-k)_+\) endpoints
with a complete preceding mechanical word of length \(k\) inside it.
The endpoints are distinct across the whole prefix, including across
different intervals. The same \(k+1\) factor dictionary applies to all
of them. Lemmas 1 and 3 therefore prove (12). Add
\(\sum\min(v_j,k)\le Rk\) to obtain (13). Apply the phase bound
separately on the \(R\) intervals and sum their exact carry identities.
QED.

This charges the shared dictionary once, rather than once per interval.
It still depends on the number of intervals. There is no uniform upper
bound here on \(R\), or on carry at other slack levels.

## 5. Excluding the full formal bounded-ramp tail as actual

The frozen bounded-ramp theorem is
[DELAYED_BOUNDED_RAMP.md](../../source-occupation-2026-12-08/cover/DELAYED_BOUNDED_RAMP.md),
Theorem 4. For \(L\ge3500\), it preserves any feasible prefix through
at most \(\lfloor L/6\rfloor\) new positions, reaches a tail boundary
\(a<2L/3\), and then sets
\[
\delta_{p+h}=1\quad(a<h<m),\qquad \delta_n=0.
\tag{15}
\]
Its valuations after the protected prefix are in \(\{1,2,3\}\),
its real endpoint is in the central band, and its optimized published
score fails. Full actualness was never asserted in that theorem.

### Corollary 5.1. No entire completion of this form is actual

Every full bounded-ramp completion in (15) fails actualness by
the end of its slack-one tail. This includes those preserving a growing
actual initial prefix. The conclusion holds throughout \(L\ge3500\),
and therefore for every nonbase certified source.

**Proof.** Suppose such a completion were actual through \(n-1\).
All its guards would hold by construction. Count only the visits
strictly after the boundary \(a\), so their number is
\[
v=m-a-1>\frac{35L}{24}-18,
\tag{16}
\]
using \(m\ge17L/8-17\). Theorem 4 with \(\sigma=1\) gives
\[
v\le2\left\lceil\frac{12(L+1)}{19}\right\rceil+1
<\frac{24(L+1)}{19}+3.
\tag{17}
\]
The lower bound in (16) exceeds the last upper bound as soon as
\(89L>10152\), in particular for \(L\ge3500\). This is a contradiction.

The constructed boundary satisfies \(a\ge1\): initially
\(\delta_p\ge49\), and if a nonempty protected prefix is used its
boundary is at least its positive length. Thus every visit counted
in (16) has index at least \(p+2\). Since
\(U_{p+2}-U_p\ge3\), a slack-one visit there has \(S_i>U_p\).
Consequently this excluded constant tail lies at or after the adaptive
stop whenever the preceding trajectory is actual. QED.

The proof uses actual integrality and distinctness. It does not use the
single-run Yu inequalities to reject the ramp: the frozen construction
satisfies those inequalities. It also does not merely invoke its missing
terminal congruence as a conclusion; the explicit overlong residence
is what contradicts actualness.

## 6. Relation to earlier results and remaining limitation

The report's mechanical-factor proposition supplies Lemma 2, and the
prior long-window theorem supplies the relevant actual divisibility and
distinctness mechanism. The earlier sparse-slack theorem in
[SLACK_OCCUPATION_AND_CARRY.md](../../residual-slack-profiles/SLACK_OCCUPATION_AND_CARRY.md),
Section 4 (report label slack:sparse), forces off-barrier checkpoints
over a full survivor with critical total. Its hypothesis of few such
checkpoints does not directly cover a long deep prefix followed by a
constant positive-slack tail.

The new scope is local to any guarded interval and any level \(\sigma\);
no critical endpoint is assumed for (8)--(14). The explicit transfer
(16)--(17) rejects the entire delayed formal tail after that deep prefix.
No literature-priority claim is made for the underlying finite-word method.

This does not contradict the earlier use of the ramp as a formal
obstruction to coefficient-only or pointwise-run arguments. Those
relaxations still accept it. The present actual arithmetic restriction
is additional information. Nor does rejecting this one sustained tail
exclude patterns that change slack sufficiently often or arrange shorter
episodes. The required total upper bound after the adaptive stop and
the bound on its first overshoot remain open.

## 7. Verification scope

verify_slack_residence.py uses exact integer and rational arithmetic.
It checks the complete mechanical factor dictionary for finite lengths,
equal-past-word divisibility on actual small integer orbits, the strip
and residence constants, the shared-dictionary inequality on the actual
base source, and the formal ramp length contradiction. The base source
is materialized only at \(r=4\). Formal ramp controls are labeled formal;
no nonbase full trajectory is constructed.

The receipt binds this note, the driver, the local report fragment, and
the inherited sources. Finite checks do not establish the imported
order-rigidity theorem or the universal statements independently of
their written proofs.

