# Counting repetitions near the fixed-time maximum

[Guide](../guide/high_losses.md) · [Chapter 17](../lean/book/Chapter17.html) ·
[Core Lean](../lean/Collatz/TopFraction.lean) ·
[Mathlib verification](../lean-mathlib/README.md#losses-above-the-threshold)

## Which heights qualify?

Take $2^t\le x<2^{t+1}$, $0\le d<t$ and let $y=T^t(x)$.
Write $M(t+1,t)$ for the largest such $y$. We count the
rows marked by the following equivalent tests.
$$
\begin{aligned}
  2\cdot 3^d y &\ge M(t+1,t)+1,\\
  y &\ge 3^{t-d},\\
  \#\text{even inputs} &\le d.
\end{aligned}
$$
The equivalence follows from $M(t+1,t)+1=2\cdot 3^t$ and
the [upper band test](../lean/Collatz/WidePeaks.lean).
See `Fibers.marked_iff`. This is a single-time question.
The starting interval moves when the time changes.

## The previous column predicts the loss

Write $H_t(d)$ for the number of marked rows, $V_t(d)$ for
the number of different heights they attain, $L_t(d)=H_t(d)-V_t(d)$.
A height with $m$ witnesses contributes $m-1$ to $L$.
For exactly $i$ falls and $h$ rises write $U_i(h)$ for the
corresponding distinct count. The [shortfall](shortfall.md)
for $i\ge1$ is
$$
 D_i(h)=1+\binom{h+i-1}i-U_i(h).
$$
It is always nonnegative. Set $A_t(d)=\sum_{i=1}^d D_i(t-i)$.

**Theorem.** For $1\le d<t$,
$$
\begin{aligned}
 H_t(d)&=\sum_{i=0}^d\binom ti,\qquad V_t(d)=\sum_{i=0}^d U_i(t-i),\\
 L_t(d)&=H_{t-1}(d-1)-d+A_t(d).
\end{aligned}
$$
The lower bound $L_t(d)\ge H_{t-1}(d-1)-d$ is an equality
exactly when $d\le3$ or $t\le6$. At $d=0$ there is one
mark and no loss. For $d\ge4$ and $t\ge d+3$,
$$
 A_t(d)\ge\binom{t-6}{d-3}.
$$

**Proof.** Each parity word of length $t$ occurs once in this
band. If the same height appeared at two fall counts, the
threshold at the smaller count would have to separate it from
itself. Thus the layers are disjoint. Layer zero loses nothing.
At layer $i\ge1$, subtract $U_i(t-i)$ from $\binom ti$ and
apply Pascal's identity. This gives $\binom{t-1}{i-1}-1+D_i(t-i)$.
Sum over $i$. For $i\le3$ the shortfall vanishes. If $t\le6$,
each further contribution has at most one rise or is the
exceptional case $(i,h)=(4,2)$, all with zero shortfall.
For $t\ge7$ the fourth contribution alone is $t-6>0$.
The stronger lower bound keeps just the last term and uses
the lower bound on $D_d$. See [HighValues](../lean-mathlib/CollatzAnalysis/HighValues.lean).

## Two relative scales

Write $T_d=(d+1)^2(d+2)+d$ and use the forward difference
in $t$, keeping $d$ fixed.

**Theorem.** For $t\ge T_d$, the following are exact.
$$
\begin{aligned}
 \Delta^{d-1} L_t(d)&=1 &&(d\ge2),\\
 \Delta^{d-3} A_t(d)&=1 &&(d\ge4).
\end{aligned}
$$
Thus the functions are eventually polynomials of respective
degrees $d-1,d-3$ and leading coefficients $1/(d-1)!$ and
$1/(d-3)!$. Their relative sizes satisfy
$$
\begin{aligned}
 \lim_{t\to\infty}\frac{t L_t(d)}{H_t(d)}&=d &&(d\ge2),\\
 \lim_{t\to\infty}\frac{t^3 A_t(d)}{H_t(d)}&=d(d-1)(d-2) &&(d\ge4).
\end{aligned}
$$

**Proof.** The threshold $T_d$ suffices for every shortfall in
the sum. For $A$ only the last one can survive $d-3$ differences.
For $L$ the surviving term is $H_{t-1}(d-1)$, by Pascal's identity.
The denominator $H_t(d)$ is a polynomial of degree $d$ with
leading coefficient $1/d!$. Compare leading coefficients after
shifting the origin to $T_d$. See [HighShortfall](../lean-mathlib/CollatzAnalysis/HighShortfall.lean)
and [HighLossRatio](../lean-mathlib/CollatzAnalysis/HighLossRatio.lean).
The Lean limits are over rational numbers.

## Scope and checks

The [regular language growth calculation](loop_spacing.md)
controls the degree at each fixed fall count. The two limits
use the exact leading coefficients supplied by the four-fall
calculation. Neither the polynomial argument nor the degree
alone provides an error estimate independent of $d$.
[Isolation of peaks](many_peaks.md) asks a stronger local
question, since even a unique height may have close competitors
among its neighbors.

[Direct iteration](../research_directions/isolated-peaks-2026-12-14/top.py) checks all thresholds
$0\le d\le8$, $d<t\le16$ against a separate digit calculation.
The [output](../research_directions/isolated-peaks-2026-12-14/top.txt) also evaluates the resulting
generating functions at later times. The checks are independent
of the Lean proof. No priority claim is made.
