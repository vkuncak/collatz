import Collatz.HeightFactors
import Collatz.ThreeHigh

/-!
# Height and the time left

Suppose we list all the distinct values at least $X$ through
step $t$. Next to each $y$ write the number of steps **left**
at its first appearance. If that was column $j$, the entry
gets $t-j$. We use the first appearance anywhere in the table.
This says nothing about how many more steps a trajectory
will take to reach 1.

Take all 16 starts through four steps and keep values at
least 21. The five [high entries](results.html#r-high-halves)
give the following table.

$$
\begin{array}{c|rrrrr|r}
 y & 23&26&35&53&80&\text{Total}\\\hline
 j & 1&2&2&3&4&\\
 4-j &3&2&2&1&0&8
\end{array}
$$

We can recover the eight without looking up any discovery
times (`FirstRows.previousCounts`). Stop just before the last
step and add the high counts for the four deadlines
$0,1,2,3$. We get $0+1+3+4$. A value discovered at $j$
is counted at exactly $j,j+1,\ldots,t-1$
(`CollatzAnalysis.Table.unused_sum`).
-/

namespace Collatz.FirstRows

open ResidueProduct

def previousCounts (N t X : Nat) :=
  (List.range t).map fun i => (highThrough N i X).length

theorem eight_steps_left :
    previousCounts 16 4 21 = [0,1,3,4] ∧ (previousCounts 16 4 21).sum = 8 ∧
    (highThrough 16 4 21).sum = 217 := by
  decide +kernel

/-!
## A conversion between height and time

Take $N=2^t$ starts, or any number with $2^t=o(N\sqrt{t+1})$.
Write $\gamma=\tfrac34\log3-\log2$. Pick real cutoffs $X$
with $X/N\to\infty$ and $X\le N e^{\gamma t}$. We count
each different $y\ge X$ once, through the deadline $t$.

**Theorem.** For this same list the mean height in units
of $X$ is asymptotic to $\gamma$ times the mean number
of steps left. Equivalently,
$$
 \frac{\sum_{y\ge X} y}{X\sum_{y\ge X}(t-j(y))}
   \longrightarrow\gamma .
$$
The number of entries cancels between the two means.
Even $X\le N e^{\gamma t+z\sqrt{t+1}}$ works for every
fixed real $z$ (`CollatzAnalysis.Table.Fits.window_time_height`).

This is an aggregate relation. The largest entry can have
**zero** steps left. The small example gives $217/(21\cdot 8)$,
still far from $\gamma\approx0.131$.

## Why the same walk gives two different sums

Look at column $i$ and the column immediately after it.
For a high cutoff, the [count through column $i$](results.html#r-all-heights),
multiplied by $X/N^2$, is approximated by $K$ times the
probability that the score of the comparison walk clears
$\log(X/N)$ at time $i$. The **weight first discovered in
column $i+1$** above the same cutoff, divided by $N^2$,
uses the same probability. Its factor tends to $\gamma K$.

Add these comparisons in time. The left count gives the
total unused time. The right weight gives the sum of the
distinct high values. We have to control all the errors
in the addition. The [moving center lemma](results.html#r-narrow-band)
does that. The [common factor](results.html#r-time-height)
then cancels.

At the center itself, $X=Ne^{\gamma t}$, we even know
the [mean time left](results.html#r-mean-left). Dividing
it by $\sqrt{t+1}$ gives limit $\sqrt{2v/\pi}/\gamma$
where $v=3(\log3)^2/16$ (`CollatzAnalysis.Table.Fits.mean_time`).
This computes a mean without assuming the [whole limiting
distribution](results.html#r-center-law).

## At the very top the answer changes

Try $X=3^{t-1}$ with $N=2^t$. Only [three values](results.html#r-top-three)
remain, all on the last row. Their first discovery times
are $t-2,t-1,t$ (`FirstRows.top_layers`). These give the
following test of the range of the theorem.
-/

theorem top_times {m i y : Nat} (e : y ∈ layer T (2^(m+2)) i)
    (l : i≤m+2) (b : 3^(m+1)≤y) :
    (i=m ∧ y=4*3^m-1) ∨ (i=m+1 ∧ y=2*3^(m+1)-1) ∨ (i=m+2 ∧ y=3^(m+2)-1) := by
  obtain ⟨x,u,rfl⟩ := mem_layer.mp e
  obtain ⟨rfl,h⟩ := high_only u.1 l b
  have a := last_value l
  by_cases h₀ : i=m
  · subst i
    rw [show m+2-m=2 by omega] at a
    omega
  by_cases h₁ : i=m+1
  · subst i
    rw [show m+2-(m+1)=1 by omega] at a
    omega
  have h₂ : i=m+2 := by omega
  subst i
  rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at a
  omega

theorem top_layers (m : Nat) :
    4*3^m-1∈layer T (2^(m+2)) m ∧
    2*3^(m+1)-1∈layer T (2^(m+2)) (m+1) ∧
    3^(m+2)-1∈layer T (2^(m+2)) (m+2) := by
  have p := Nat.pow_pos (n:=m) (by decide : 0<3)
  have h (y : Nat) (r : y=4*3^m-1 ∨ y=2*3^(m+1)-1 ∨ y=3^(m+2)-1) :
      ∃ i, y∈layer T (2^(m+2)) i ∧
        ((i=m ∧ y=4*3^m-1) ∨ (i=m+1 ∧ y=2*3^(m+1)-1) ∨ (i=m+2 ∧ y=3^(m+2)-1)) := by
    obtain ⟨a,b⟩ := (top_three m y).mpr r
    obtain ⟨i,l,e⟩ := mem_seen.mp a
    exact ⟨i,e,top_times e l b⟩
  obtain ⟨i,a,u⟩ := h _ (.inl rfl)
  obtain ⟨j,b,v⟩ := h _ (.inr (.inl rfl))
  obtain ⟨k,c,w⟩ := h _ (.inr (.inr rfl))
  simp only [Nat.pow_succ] at u v w
  rw [show i=m by omega] at a
  rw [show j=m+1 by omega] at b
  rw [show k=m+2 by omega] at c
  exact ⟨a,b,c⟩

/-!
## Exercise 14.3

**Statement.** For $t\ge2$ take $N=2^t$ and $X=3^{t-1}$.
Calculate the height to time ratio above. What is its limit?

<details class="proof" markdown="1">
<summary>Solution</summary>

The unused times add to $2+1+0=3$. Set $r=3^{t-2}$.
The heights are $4r-1,6r-1,9r-1$ and $X=3r$. Their
sum divided by $3X$ is
$$
 \frac{19r-3}{9r}\longrightarrow \frac{19}{9}.
$$
This limit is much larger than $\gamma$. See the [checked
calculation](results.html#r-top-clock).

</details>
-/

end Collatz.FirstRows
