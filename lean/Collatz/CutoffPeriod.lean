import Collatz.ExtraRows

/-!
# A period in table size

Hold the horizon $n$ fixed and vary $N$. For example,
the cost $Q_5(28)$ is one. What is $Q_5(28+32)$?
We will get one again and see why this continues.

At a large cutoff $N\ge2^n$ we only need cells
$(x,t)$ where the actual path wins the multiplier
comparison (no `Multiplier.Loss`), with ties awarded
to the smallest start. Here is why. For any height
missed even with $b$ extra rows take the least start
reaching it in time. Use its earliest visit, say
at $i\le n$. The estimate there can only be worse.
The start must be at least $2^i$, since smaller
starts are covered even at size $2^i$.

Now apply the [binary minimum theorem](Chapter25.html)
to this cell. Its path wins. As in
[Chapter 30](Chapter30.html), core Lean uses the
statement `Multiplier.WinsAbovePeriod`. The
[Mathlib proof](results.html#r-cutoff-period) supplies it.
For $N\ge3^n$ even this input is unnecessary. A missed
height must be at least $N$, so the [ternary comparison](results.html#r-one-shift)
already gives a winning visit.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {N n t x b : Nat}

def CoversWinners (N n b : Nat) :=
  ∀ x<N, ∀ t≤n, ¬Loss x t → profileStart t (walk t x)<N+b

theorem covered_winners (e : extraRows N n≤b) : CoversWinners N n b :=
  fun x l t h _ => extra_cells.mp e x l t h

theorem winners_base (r : WinsAbovePeriod ∨ 3^n≤N) (h : 2^n≤N) :
    extraRows N n≤b ↔ CoversWinners N n b := by
  refine ⟨covered_winners,fun g => extra_spec.mpr ?_⟩
  intro t u y p
  obtain ⟨i,l,a,f⟩ := first_minimum t y
  have j := Nat.le_trans l u
  apply predicted_later _ l
  by_cases e : leastInput t y<2^i
  · have v := full_prediction (Nat.le_refl i) (all_seen.mpr ⟨_,i,e,Nat.le_refl _,a⟩)
    have := Nat.le_trans (Nat.pow_le_pow_right (by decide) j) h
    exact predicted_start.mpr (Nat.lt_of_lt_of_le (predicted_start.mp v) (by omega))
  by_cases v : y<N
  · exact predicted_later (i:=0) (by simp [Predicted,profile];omega) (Nat.zero_le _)
  have q : ¬Loss (leastInput t y) i := by
    rcases r with z|z
    · exact z _ _ (Nat.le_of_not_gt e) f.least
    apply least_wins_high _ f.least
    rw [a]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) j) (by omega)
  have w := g _ ((least_seen ..).mpr p) i j q
  rw [a] at w
  exact predicted_start.mpr w

theorem winners_enough (r : WinsAbovePeriod) (h : 2^n≤N) :
    extraRows N n≤b ↔ CoversWinners N n b :=
  winners_base (.inl r) h

/-!
# Translate a winner by a binary block

Adding $2^n$ to a start preserves the first $t\le n$
choices of branches. So it preserves winning and the
[integer correction](Chapter27.html) on a winning
visit. The inverse estimate on that visit therefore
increases by exactly $2^n$.

Apply this to the last $N$ rows of the enlarged table
of size $2^n+N$. Its first $2^n$ rows are already
covered. Thus $Q_n(N+2^n)$ is the exact number of
extra rows needed to cover **just the winners** in
the original table, for every $N\ge0$.
-/

theorem loss_block (l : t≤n) : Loss (x+2^n) t ↔ Loss x t := by
  rw [show 2^n=2^t*2^(n-t) by rw [← Nat.pow_add,Nat.add_sub_of_le l]]
  exact loss_shift ..

theorem estimate_lifts (p : ¬Loss x t) (j : Nat) :
    profileStart t (walk t (x+2^t*j))=profileStart t (walk t x)+2^t*j := by
  obtain ⟨w,rfl,a⟩ := path_word x t
  have g := a.periods j
  have v : ¬Loss (x+2^w.length*j) w.length := by rw [loss_shift];exact p
  rw [show walk w.length (x+2^w.length*j)=_ from g.orbit_eq,estimate_tag g (passes_of_survives v)]
  change _=profileStart _ (orbit T _ _)+_
  rw [estimate_tag a (passes_of_survives p)]
  omega

theorem estimate_block (l : t≤n) (p : ¬Loss x t) :
    profileStart t (walk t (x+2^n))=profileStart t (walk t x)+2^n := by
  rw [show 2^n=2^t*2^(n-t) by rw [← Nat.pow_add,Nat.add_sub_of_le l]]
  exact estimate_lifts p _

theorem winners_shift :
    CoversWinners (N+2^n) n b ↔ CoversWinners N n b := by
  constructor
  · intro f x l t u w
    have q := f (x+2^n) (by omega) t u (fun p => w ((loss_block u).mp p))
    rw [estimate_block u w] at q
    omega
  intro f v l t u w
  by_cases e : v<2^n
  · have a := full_prediction u (all_seen.mpr ⟨v,t,e,Nat.le_refl _,rfl⟩)
    exact Nat.lt_of_lt_of_le (predicted_start.mp a) (by omega)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [Nat.add_comm (2^n)] at w l ⊢
  have p : ¬Loss x t := fun g => w ((loss_block u).mpr g)
  rw [estimate_block u p]
  have := f x (by omega) t u p
  omega

theorem second_cutoff (r : WinsAbovePeriod) :
    extraRows (N+2^n) n≤b ↔ CoversWinners N n b :=
  (winners_enough r (Nat.le_add_left ..)).trans winners_shift

theorem late_period (h : 3^n≤N) : extraRows (N+2^n) n=extraRows N n := by
  have e (b : Nat) : extraRows (N+2^n) n≤b ↔ extraRows N n≤b :=
    (winners_base (.inr (Nat.le_trans h (Nat.le_add_right N (2^n)))) (Nat.le_add_left ..)).trans
      (winners_shift.trans (winners_base (.inr h) (Nat.le_trans
        (Nat.pow_le_pow_left (by decide) n) h)).symm)
  exact Nat.le_antisymm ((e _).mpr (Nat.le_refl _)) ((e _).mp (Nat.le_refl _))

theorem cost_drops (r : WinsAbovePeriod) (N n : Nat) :
    extraRows (N+2^n) n≤extraRows N n :=
  (second_cutoff r).mpr (covered_winners (Nat.le_refl _))

theorem cost_period (r : WinsAbovePeriod) (h : 2^n≤N) :
    extraRows (N+2^n) n=extraRows N n :=
  Nat.le_antisymm (cost_drops r _ _) ((winners_enough r h).mpr
    ((second_cutoff r).mp (Nat.le_refl _)))

theorem cost_blocks (r : WinsAbovePeriod) (h : 2^n≤N) (j : Nat) :
    extraRows (N+2^n*j) n=extraRows N n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,cost_period r (by omega),ih]

theorem five_family (j : Nat) : extraRows (28+32*j) 5=1 := by
  have p : ¬Loss 27 5 := fun h => (by decide +kernel : ¬rejected 27 5)
    ((rejected_iff_loss ..).mpr h)
  have a := extra_le (show 27+2^5*j<28+32*j by omega) (Nat.le_refl 5)
  rw [estimate_lifts p,error71.1,error71.2.2.2.2.1] at a
  have := extra_quarter (28+32*j) 5
  omega

/-!
## How far back does the periodicity go?

The first shift can only decrease the cost
(`Multiplier.cost_drops`). For all later shifts
the two costs are equal. What could make the first
shift different? At some date the earliest visit
from the true least starting row would have to
lose the multiplier contest. The criterion below
makes the link with [the two period questions](results.html#r-binary-ternary)
explicit. A universal positive answer there would
give the period here right from zero.

## Exercise 40.2

**Statement.** At size $28+32j$ how many extra rows
does one need for the predictions through step five?
What about the records for $j\ge1$?

<details class="proof" markdown="1">
<summary>Solution</summary>

One extra row is necessary and sufficient. Row
$27+32j$ still wins and its estimate at step five is
$28+32j$. The quarter bound allows no larger error.
For $j\ge1$ this table has at least 32 rows so every
new running record is already predicted.

</details>
-/

theorem period_from_start (r : WinsAbovePeriod)
    (h : ∀ t≤n, ∀ x, OwnRow x t → ¬Loss x t) (N : Nat) :
    extraRows (N+2^n) n=extraRows N n := by
  refine Nat.le_antisymm (cost_drops r ..) (extra_spec.mpr ?_)
  intro t u y p
  obtain ⟨i,l,e,f⟩ := first_minimum t y
  have j := Nat.le_trans l u
  have a := (second_cutoff (N:=N) (n:=n) r).mp (Nat.le_refl _)
    _ ((least_seen ..).mpr p) i j (h _ j _ f)
  rw [e] at a
  exact predicted_later (predicted_start.mpr a) l

end Collatz.Multiplier
