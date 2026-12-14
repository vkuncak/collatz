import Collatz.IsolatedRows

/-!
# How many different isolated heights are there?

We saw that isolated rows carry a positive share of the
squares. Could a few large **values** account for this
entire share by occurring many times? Count distinct values
again, as in Chapter 14, this time in the single column at
time $t$. Keep the whole neighborhood inside $[0,2^t)$.

Here is an integer test. Use $h$ for the number of rises
(`oddCount`), and $y=T^t(x)$ for the height. A start $x$
must pass three tests.

1. Its height exceeds $L$ times each of the $r$ neighbors
   on either side (`Neighbors.standsOut`).
2. The rise count lies within $6\sqrt t$ of $9t/10$.
3. The height is at least $3^h/27$.

Why this interval? Weighting by the square of the slope
numerator makes a rise have probability $9/10$. We allow
a multiple of the square root of time on each side of the
mean. The last test keeps the height within a fixed factor
of the largest size possible with that many rises.

To check the second condition with natural numbers, square
$10h-9t$ and move the negative term to the right.
-/

namespace Collatz.Neighbors

def centralCount (t h : Nat) : Prop :=
  100*h^2 + 81*t^2 ≤ 180*h*t + 3600*t

instance (t h : Nat) : Decidable (centralCount t h) := by
  unfold centralCount
  infer_instance

def highPeak (t r L x : Nat) : Bool :=
  decide (r ≤ x ∧ x+r < 2^t ∧ standsOut t r L (x-r) = true ∧
    centralCount t (oddCount t x) ∧ 3^oddCount t x ≤ 27 * walk t x)

def peakValues (t r L : Nat) : List Nat :=
  (((List.range (2^t)).filter (highPeak t r L)).map (walk t)).eraseDups

theorem peakValues_iff (t r L y : Nat) : y ∈ peakValues t r L ↔
    ∃ x < 2^t, highPeak t r L x = true ∧ walk t x = y := by
  simp only [peakValues,List.mem_eraseDups,List.mem_map,List.mem_filter,List.mem_range]
  grind

theorem first_occurrences {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a t =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,first_occurrences _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem peakValues_nodup (t r L : Nat) : (peakValues t r L).Nodup :=
  first_occurrences _

theorem peak_sample : peakValues 4 1 3 = [13,17] ∧ peakValues 5 1 3 = [20,26,40] := by
  decide +kernel

/-!
## A count with repetitions removed

For $t=4,r=1,L=3$, the two peaks of the previous lesson
survive all three tests. One step later the list is
$20,26,40$ (`Neighbors.peak_sample`). Repetitions are
removed before we count (`Neighbors.peakValues_nodup`).

**Theorem.** Fix $r\ge0$ and a positive integer $L$.
Let $P_t$ be the list of surviving heights
(`Neighbors.peakValues`). For every sufficiently large $t$,
$$
 \sum_{y\in P_t}y^2>10^t/500.
$$
Moreover the [exponential rate](results.html#r-peak-rate)
is exact. With natural logarithms,
$$
 \frac{\log |P_t|}{t}\longrightarrow
 \log 10-\tfrac9{10}\log 9 .
$$
So each additional step multiplies the count by about
$1.384$ **on a geometric average**. The theorem does not
claim a limit for successive ratios.

## Why one height cannot absorb all the weight

Use the [isolated rows](results.html#r-isolated-share)
for a radius at least 100. Ignore a few rows at the end
to keep the whole window inside the interval. The mean
of the [scaled correction](results.html#r-room-moments)
is at most $1/2$, so little weight is lost by requiring
it to be at most 100. The variance of the rise count
controls the loss from test 2. Small endpoints already
carry little weight, taking care of test 3.

Now suppose we kept two rows with equal height and equal rise
count. They have a balanced meeting. The smaller start has
scaled correction at most 100, so the other is in its
excluded window. That contradicts isolation.

For a fixed output $y$, test 3 and the upper bound on a
[least endpoint](results.html#r-source-digits) give
$$
 y<3^h\le27y.
$$
At most three integer exponents are possible. Thus we can
name a row by its output and its rise count modulo three.
This [multiplicity bound](results.html#r-peak-tags) applies
to the subset used in the proof. The list we compute can
include more heights. The surviving share of squares is
enough to prove the lower bound even after division by three.

## Recovering the count from the sum of squares

Write $u=9t/10$ and $s=6\sqrt t$. Every output in $P_t$
lies between $3^{u-s}/27$ and $3^{u+s}$. Trap each square
between the squares of these two endpoints and use the
sum estimate. This gives [finite bounds](results.html#r-peak-count)
which agree on the exponential rate.

The same rate holds if we keep **all** isolated heights
in that height interval, dropping the rise test on their
witnesses. Both versions concern different values in a single
column. A value could have appeared earlier in the table.
-/

end Collatz.Neighbors
