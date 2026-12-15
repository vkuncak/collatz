import Collatz.LargerTables
import Collatz.VolumeHeight

/-!
# Return to the maximum

Let $R(k,t)$ be the largest height reached from
$0\le x<2^k$ **through** time $t$. For $k>0$ this
is also the running maximum of the exact band maxima
$M(k,i)$ for $0\le i\le t$
(`WordComparison.runningMax` and `FirstRows.maximum_iff`).

Take the largest **predicted** height instead and call it
$P(k,t)$ (`Multiplier.predictedPeak`). All predictions
are true visits. Combining this with the cover from the
previous lesson gives, for $k\ge500$,
$$
                  P(k,t)\le R(k,t)\le P(k+1,t).
$$
Both inequalities keep the deadline unchanged. We can
now apply [Chapter 13](results.html#r-volume-height)
with a predicted peak in place of an observed peak.
-/

namespace Collatz.Multiplier

open FirstRows WordComparison

variable {k m b t : Nat}

def predictedPeak (k t : Nat) :=
  ((detected (2^k) t).max?).getD 0

theorem predicted_peak_iff (k t b : Nat) :
    predictedPeak k t≤b ↔ ∀ y, Predicted (2^k) t y → y≤b := by
  unfold predictedPeak
  cases e : (detected (2^k) t).max? with
  | none => exact ⟨fun _ y p => (List.ne_nil_of_mem (mem_detected.mpr p)
      (List.max?_eq_none_iff.mp e)).elim,fun _ => Nat.zero_le _⟩
  | some y =>
    obtain ⟨w,h⟩ := List.max?_eq_some_iff.mp e
    exact ⟨fun l z p => Nat.le_trans (h z (mem_detected.mpr p)) l,
      fun g => g y (mem_detected.mp w)⟩

theorem peak_le (h : 0<k) (t : Nat) : predictedPeak k t≤runningMax k t :=
  (predicted_peak_iff ..).mpr fun y p =>
    (maximum_iff h t).mp (Nat.le_refl _) y (predicted_sound p)

theorem peak_sandwich (h : 500≤k) (t : Nat) :
    predictedPeak k t≤runningMax k t ∧ runningMax k t≤predictedPeak (k+1) t := by
  refine ⟨peak_le (by omega) _,(maximum_iff (by omega : 0<k) t).mpr (fun y w => ?_)⟩
  exact (predicted_peak_iff ..).mp (Nat.le_refl _) y (next_bit h (Nat.lt_succ_self _) w)

/-!
# One check with consequences for all time

Take an integer $m$ and a deadline
$t> C_m=29^m+2\cdot27^m$ (`FirstRows.capacity`).
Suppose the largest **prediction** for $k+1$ bits
is below $32^m$ at that deadline.

* Then $R(k,t)<32^m$. By the [counting argument](results.html#r-volume-height)
  there are no new heights for the smaller table from
  time $5m+t$ on.
* Every height the smaller table **ever** visits is
  predicted in the larger table by $5m+t-1$.
* Every such height is below $3^{5m}$. Look back $5m$
  steps from its first visit. The starting height of
  those steps was below $32^m=2^{5m}$. Apply the
  [sharp elementary bound](Chapter01.html)
  (`TwoSided.forward`). An earlier visit needs only the
  original bound at time $t$.
-/

theorem last_discovery {x : Nat} (h : 500≤k)
    (p : predictedPeak (k+1) t<32^m) (l : capacity m<t) (u : x<2^k) (n : Nat) :
    ∃ i, i<5*m+t ∧ walk n x ∈ seen T (2^k) i := by
  have w := width_cap (by omega : 0<k)
    (Nat.lt_of_le_of_lt (peak_sandwich h t).2 p)
  have e : width T (2^k) (5*m+t)=0 := by
    apply Classical.byContradiction
    intro g
    have := Nat.le_mul_of_pos_right t (show 0<width T (2^k) (5*m+t) by omega)
    omega
  obtain ⟨i,z,_,f,g⟩ := first_of u T n
  refine ⟨i,Nat.lt_of_not_ge fun b => ?_,all_seen.mpr ⟨z,i,f.1,Nat.le_refl _,g⟩⟩
  have c := mem_rows.mpr (f.prefix b)
  rw [List.length_eq_zero_iff.mp e] at c
  contradiction

theorem all_predictions {x : Nat} (h : 500≤k)
    (p : predictedPeak (k+1) t<32^m) (l : capacity m<t) (u : x<2^k) (n : Nat) :
    Predicted (2^(k+1)) (5*m+t-1) (walk n x) := by
  obtain ⟨i,b,w⟩ := last_discovery h p l u n
  exact predicted_later (next_bit h (Nat.lt_succ_self _) w) (by omega)

theorem peak_ceiling {x : Nat} (h : 500≤k)
    (p : predictedPeak (k+1) t<32^m) (l : capacity m<t) (u : x<2^k) (n : Nat) :
    walk n x<3^(5*m) := by
  have f : 5*m≤29^m := by
    clear p l
    induction m with
    | zero => decide
    | succ m ih =>
      have := Nat.pow_pos (n:=m) (by decide : 0<29)
      rw [Nat.pow_succ]
      omega
  have low := Nat.lt_of_le_of_lt (peak_sandwich h t).2 p
  have small (z j : Nat) (a : z<2^k) (b : j≤t) : walk j z<2^(5*m) := by
    rw [Nat.pow_mul]
    exact Nat.lt_of_le_of_lt ((maximum_iff (by omega : 0<k) _).mp
      (Nat.le_refl _) _ (all_seen.mpr ⟨z,j,a,b,rfl⟩)) low
  obtain ⟨i,b,w⟩ := last_discovery h p l u n
  obtain ⟨z,j,a,r,e⟩ := all_seen.mp w
  rw [← e]
  by_cases c : j≤t
  · exact Nat.lt_of_lt_of_le (small z j a c) (Nat.pow_le_pow_left (by decide) _)
  unfold capacity at l
  obtain ⟨s,d⟩ := Nat.exists_eq_add_of_le (by omega : 5*m≤j)
  have q := TwoSided.forward (5*m) (walk s z)
  rw [d,Nat.add_comm,orbit_add]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (5*m))
  rw [Nat.mul_comm _ (3^(5*m))]
  exact Nat.le_trans q (Nat.mul_le_mul_left _ (small _ _ a (by omega)))

/-!
# How much would these certificates prove?

**Theorem.** All trajectories are bounded if and only
if, for every $k\ge500$, there is an $m$ such that
$$
              P(k+1,C_m+1)<32^m.
$$
One such observation certifies the smaller table.
Conversely, if all trajectories are bounded then the
larger table itself is bounded, so some $m$ works
for that table.

This makes the quantifiers explicit. The finite check
may be very expensive. Its purpose is to connect the
inverse estimate to a bound on actual heights at all
future times. The exponent 500 is a sufficient threshold
in the comparison proof.
-/

theorem bounded_by_peaks :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔
    ∀ k, 500≤k → ∃ m, predictedPeak (k+1) (capacity m+1)<32^m := by
  constructor
  · intro g k _
    have w := all_bounded_iff.mp g
    have z := (rate_zero T (2^(k+1))).mpr (fun x _ h => w ⟨x,h⟩)
    obtain ⟨m,u⟩ := (low_iff (Nat.succ_pos k)).mp ((band_rate _).mp z)
    exact ⟨m,Nat.lt_of_le_of_lt (peak_le (Nat.succ_pos k) _) u⟩
  intro g x
  obtain ⟨m,h⟩ := g (500+x) (by omega)
  have b : x<2^(500+x) := Nat.lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n:=500+x))
  exact ⟨3^(5*m),fun t => Nat.le_of_lt (peak_ceiling (by omega) h (Nat.lt_succ_self _) b t)⟩

/-!
## Exercise 39.2

**Statement.** Suppose the predictions at size $2^{k+1}$
and time $C_m+1$ stay below $32^m$, with $k\ge500$.
Which starting values have a proved height bound, and
does the argument give convergence?

<details class="proof" markdown="1">
<summary>Solution</summary>

Every start below $2^k$ stays below $3^{5m}$ forever.
Finitely many possible heights force a repeated value.
This does not tell us which cycle follows. The bound
on predictions alone gives no such conclusion here for
the additional rows $2^k,\ldots,2^{k+1}-1$.

</details>

**Open question** Can one prove that the displayed
inequality holds for some $m$ at each $k\ge500$?
Even a positive answer would leave the cycle problem.
For a finite investigation, how small an enlargement
of the starting interval covers the original table at
every deadline? Does the answer change if we ask only
for the new running records?
-/

end Collatz.Multiplier
