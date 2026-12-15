import Collatz.CountDates

/-!
# How counting can prove convergence

Begin at time $k$ with the [full-period count](Chapter48.html)
for $n=2^k$. For each subsequent time subtract just the
first drops at that time (`DropScan.next_by_ranks`).
If the count reaches zero, every start from 2 through
$n-1$ has dropped (`DropScan.all_drop_iff`). Strong
induction then proves convergence, and $n$ falls immediately
for $k>0$. A positive count at a deadline means only that
more work is needed.

## Exercise 50.1

**Statement.** Use the starts 2 through 8. Which are
still waiting after three shortcut steps? Use the ranks
for times 4 through 7 to finish the proof.

<details class="proof" markdown="1">
<summary>Solution</summary>

Only 3 and 7 remain. At time 4 the word with two
rises followed by two falls has address $-5/9\bmod16=3$.
The first-drop counts at times 4, 5, 6, 7 are $1,0,0,1$.
Thus the final count is zero. Lean checks the counts
(`DropScan.short_counts`) and uses the general identity
to prove the deadline (`DropScan.eight_by_counts`).
The last path is $7,11,17,26,13,20,10,5$.

</details>

## The first nine steps beyond the period [NoLean]

The [experiment](https://github.com/vkuncak/collatz/blob/main/research_directions/inverse-error-2026-12-15/count_results.txt)
on $2\le x<2^{64}$ gives **3,056,696,450,454,984**
first drops at time 65. Taking half the count for a
whole period would give 42,288,324 too few.
After step 73 there are still **16,277,367,199,623,761**
waiting. The [height record through that same date](Chapter47.html)
is known exactly in Lean. Bounding that height leaves
the later first drops unresolved.

The rank identities and the count at time 64 have
Lean proofs. The large computations after time 64 use
C++ and make no contribution to the proof of the
[verified convergence interval](Chapter44.html).

**Open question.** Can we also produce the remaining
starts with little work per output and without keeping
a list comparable in size to the entire search?
-/

namespace Collatz.DropScan

open ResidueProduct WordGrowth

variable {t n x a b k : Nat}

def lateRows (n t : Nat) := (List.range n).filter fun x => decide (Waiting t x)

theorem late_initial (k : Nat) : lateRows (2^k) k = waitingRows k := by
  rw [lateRows,waitingRows,List.range_eq_range']

theorem separate_date (x t : Nat) :
    Waiting (t+1) x ↔ Waiting t x ∧ x≤walk (t+1) x := by
  refine ⟨fun ⟨u,g⟩ => ⟨⟨u,fun i l => g i (by omega)⟩,g _ (Nat.le_refl _)⟩,?_⟩
  rintro ⟨⟨u,g⟩,h⟩
  refine ⟨u,?_⟩
  intro i l
  by_cases a : i=t+1
  · rwa [a]
  exact g i (by omega)

theorem split_date (x t : Nat) : (2≤x ∧ FirstAt (t+1) x) ↔ Waiting t x ∧ walk (t+1) x<x := by
  simp only [FirstAt,Waiting,Nat.lt_succ_iff,and_assoc]

private theorem split_sum (t : Nat) (xs : List Nat) :
    (xs.filter (fun x => decide (Waiting (t+1) x))).length +
    (xs.filter (fun x => decide (2≤x ∧ FirstAt (t+1) x))).length =
    (xs.filter (fun x => decide (Waiting t x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [separate_date,split_date] at ih
    simp only [List.filter_cons,decide_eq_true_eq,separate_date,split_date]
    by_cases p : Waiting t x
    · rcases Nat.lt_or_ge (walk (t+1) x) x with h|h <;>
        simp only [p,true_and,h,Nat.not_lt_of_ge,Nat.not_le_of_gt,
          ite_true,ite_false,List.length_cons] <;> omega
    simp only [p,false_and,ite_false]
    exact ih

theorem subtract_hits (p : 0<t) :
    (lateRows n t).length+(droppingRows n t).length=(lateRows n (t-1)).length := by
  cases t with
  | zero => contradiction
  | succ t => exact split_sum t (List.range n)

theorem next_by_ranks (u : n≤2^(a+b)) (p : 3≤a+b) (l : a+b≤447) :
    (lateRows n (a+b)).length+ranked (endsAt (a+b)) a b n=
      (lateRows n (a+b-1)).length := by
  rw [drops_by_ranks u p l,subtract_hits (by omega)]

theorem all_drop_iff (n t : Nat) :
    Deadline n t ↔ (lateRows (n+1) t).length=0 := by
  rw [List.length_eq_zero_iff,lateRows,List.filter_eq_nil_iff]
  simp only [List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]
  constructor
  · rintro f x h ⟨p,w⟩
    obtain ⟨i,u,k⟩ := f x p h
    exact Nat.not_lt_of_ge (w _ u) k
  intro f x p h
  apply Classical.byContradiction
  intro g
  exact f x h ⟨p,fun i l => Nat.le_of_not_gt fun k => g ⟨i,l,k⟩⟩

theorem short_counts :
    (lateRows 9 3).length=2 ∧ ranked (endsAt 4) 2 2 9=1 ∧ ranked (endsAt 5) 3 2 9=0 ∧
    ranked (endsAt 6) 3 3 9=0 ∧ ranked (endsAt 7) 4 3 9=1 := by decide +kernel

theorem eight_by_counts : Deadline 8 7 := by
  have step (a b : Nat) (u : 9≤2^(a+b)) (p : 3≤a+b) (l : a+b≤447) :=
    next_by_ranks u p l
  have g4 := step 2 2 (by decide) (by decide) (by decide)
  have g5 := step 3 2 (by decide) (by decide) (by decide)
  have g6 := step 3 3 (by decide) (by decide) (by decide)
  have g7 := step 4 3 (by decide) (by decide) (by decide)
  rw [all_drop_iff]
  obtain ⟨c,d,e,f,g⟩ := short_counts
  simp only [Nat.reduceAdd,Nat.reduceSub] at g4 g5 g6 g7 ⊢
  omega

end Collatz.DropScan
