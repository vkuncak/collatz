import Collatz.FourFalls

/-!
# Chapter overview

Imagine printing one column of the Collatz table. We want to
know how many **different** large numbers are on the page.
Start at every integer with $t+1$ bits and take exactly $t$
shortcut steps ($T^t x$, computed by `walk`). In each row mark the
last entry if it is at least $3^{t-d}$. This threshold is a
simple fraction of the largest entry plus one (`WordGrowth.M`).
It accepts exactly the paths with at most $d$ falls.

[Chapter 15](Chapter15.html) counted marked rows and studied
their neighbors. [Chapter 16](Chapter16.html) counted heights
for a prescribed number of falls. We can now combine the
answers. If the same marked number occurs three times,
cross out two copies. How many entries do we cross out in all?
-/

/-!
# How high is the cutoff?

Write $M=M(t+1,t)$. The all-odd path from $2^{t+1}-1$
gives $M+1=2\cdot 3^t$ (`WordGrowth.before_cut`).
For a budget of $d<t$ falls, mark entries at least
$$
3^{t-d}=\frac{M+1}{2\cdot 3^d}.
$$
For instance $d=2$ means one eighteenth of the shifted
maximum. By `Neighbors.upper_band_iff` the mark depends only
on the number of even inputs (`WordGrowth.falls`). No
iteration after time $t$ enters this test.
-/

namespace Collatz.Fibers

open WordGrowth

theorem shifted_max (t : Nat) : M (t+1) t+1 = 2*3^t := by
  rw [before_cut (by omega) (by omega),Nat.add_sub_cancel_left,Nat.pow_one,Nat.mul_comm]

theorem marked_iff {x t d : Nat} (sz : bits (t+1) x) (lt : d<t) :
    M (t+1) t+1 ≤ 2*3^d*walk t x ↔ falls t x ≤ d := by
  rw [Neighbors.upper_band_iff sz lt,shifted_max]
  have e : 2*3^t = 2*3^d*3^(t-d) := by
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt lt)]
  rw [e]
  exact Nat.mul_le_mul_left_iff (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))

/-!
## A whole column in small pieces

Write $H_t(d)$ for the number of marks and $V_t(d)$ for
the number of different marked values. Let $L_t(d)=H_t(d)-V_t(d)$.
A value cannot come from two different fall counts. Indeed,
if the counts differ, use the smaller one as a budget.
The same value would be both marked and unmarked.

At exactly $i$ falls there are $\binom ti$ starts. Write
$U_i(t-i)$ for the number of values they produce. Thus
$$
\begin{aligned}
 H_t(d)&=\sum_{i=0}^d \binom ti,\\
 V_t(d)&=\sum_{i=0}^d U_i(t-i).
\end{aligned}
$$
For $i\ge1$, [the last step bound](results.html#r-last-bound)
gives $U_i(t-i)\le 1+\binom{t-1}i$. Call the difference
$D_i(t-i)$. Pascal's identity now gives the number to
cross out from layer $i$ as
$$
 \binom{t-1}{i-1}-1+D_i(t-i).
$$
Summing over $1\le i\le d$ gives our
[formula for the whole column](results.html#r-loss-formula).
For $1\le d<t$,
$$
\begin{aligned}
 L_t(d)&=H_{t-1}(d-1)-d+A_t(d),\\
 A_t(d)&=\sum_{i=1}^d D_i(t-i).
\end{aligned}
$$
Only the last term requires more than binomial coefficients.
The first three layers have zero shortfall. The fourth
contributes $\max(t-6,0)$.

## Exercise 17.1

**Statement.** Take $t=16$ and $d=4$. How many marked
entries survive after we cross out repeats?

<details class="proof" markdown="1">
<summary>Solution</summary>

There are $1+16+120+560+1820=2517$ marks.
The previous column gives $1+15+105+455=576$.
Add the fourth layer's correction to get
$L_{16}(4)=576-4+10=582$. This leaves **1935** different
values. The budget in the previous column is one smaller.

</details>

## What happens as we move to later columns?

Keep $d$ fixed and increase $t$ by one at a time. Each new
column uses inputs with one more bit. We are comparing
different sets of starts. Write $\Delta f(t)=f(t+1)-f(t)$.

For $d\ge4$, [the last layer](results.html#r-shortfall)
in $A_t(d)$ eventually has degree $d-3$ in $t$, and its
$(d-3)$rd difference is one. Every earlier contribution
has smaller degree or is zero. The same argument for
$L_t(d)$ leaves the previous column's binomial sum in
the lead. Its $(d-1)$st difference is one for $d\ge2$.

[Dividing the counts](results.html#r-loss-limit) shows what
this means for the share crossed out. As $t$ grows, for
each fixed $d\ge2$,
$$
 t\,\frac{L_t(d)}{H_t(d)}\longrightarrow d .
$$
For fixed $d\ge4$ we can also see how much of this loss
the binomial prediction missed.
$$
 t^3\,\frac{A_t(d)}{H_t(d)}
 \longrightarrow d(d-1)(d-2).
$$
These limits have different scales. At $d=4$, increasing
$t$ tenfold eventually divides the first share by about
ten and the second by about a thousand. The proof so far
uses a different polynomial for each budget.
-/

end Collatz.Fibers
