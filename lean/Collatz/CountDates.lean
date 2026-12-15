import Collatz.PairAddress

/-!
# Going back to actual integers

We now have two ways to count. Test each $x<n$ along
its actual path (`DropScan.exactRows`), or count by
ranks. For $n\le2^{a+b}$ they agree for **any** rule
on the intermediate odd counts (`DropScan.ranked_eq`).
The corresponding lists of starts have the same members
and no repeats. Their orders can differ.

For $3\le a+b\le447$ we can therefore count the first
drops among $2\le x<n$ exactly (`DropScan.drops_by_ranks`).
Why begin at three? A parity test alone could include 1
at time two. Its first two steps are $1,2,1$, with
multiplier $3/4$. By time three our proposed first-drop
test requires growth at time two, which excludes 1.
-/

namespace Collatz.DropScan

open ResidueProduct WordGrowth

variable {a b t n x k : Nat}

def exactRows (P : Nat→Nat→Prop) [DecidableRel P] (t n : Nat) :=
  (List.range n).filter fun x => decide (∀ i≤t, 0<i → P i (oddCount i x))

def joinedRows (P : Nat→Nat→Prop) [DecidableRel P] (a b n : Nat) :=
  ((together P a b).filter fun w => decide (address w<n)).map address

variable (P : Nat→Nat→Prop) [DecidableRel P]

theorem joined_nodup (a b n : Nat) : (joinedRows P a b n).Nodup := by
  unfold joinedRows
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ (together_nodup P a b))
  intro u v f g h e
  have p := ((together_iff P).mp (List.mem_filter.mp f).1).1
  have q := ((together_iff P).mp (List.mem_filter.mp g).1).1
  exact h (address_inj (p.trans q.symm) e)

theorem joined_exact (u : n≤2^(a+b)) :
    x∈joinedRows P a b n ↔ x∈exactRows P (a+b) n := by
  simp only [joinedRows,exactRows,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq,together_iff]
  constructor
  · rintro ⟨w,⟨⟨l,e⟩,p⟩,rfl⟩
    exact ⟨p,by rw [← l]; exact (pass_iff (realizes_address w)).mp e⟩
  rintro ⟨p,r⟩
  obtain ⟨w,l,e⟩ := word_of_size (Nat.lt_of_lt_of_le p u)
  subst x
  exact ⟨w,⟨⟨l,(pass_iff (realizes_address w)).mpr (by rwa [l])⟩,p⟩,rfl⟩

theorem ranked_eq (l : n≤2^(a+b)) :
    ranked P a b n=(exactRows P (a+b) n).length := by
  have d : (exactRows P (a+b) n).Nodup := List.Pairwise.filter _ List.nodup_range
  have h := joined_nodup P a b n
  have c := Nat.le_antisymm
    (h.length_le_of_subset (fun _ r => (joined_exact P l).mp r))
    (d.length_le_of_subset (fun _ r => (joined_exact P l).mpr r))
  rw [joinedRows,List.length_map] at c
  exact (ranks_count P l).trans c

instance (t : Nat) : DecidableRel (endsAt t) := by
  intro i h
  unfold endsAt
  infer_instance

instance (t x : Nat) : Decidable (FirstAt t x) := by
  unfold FirstAt
  infer_instance

def droppingRows (n t : Nat) :=
  (List.range n).filter fun x => decide (2≤x ∧ FirstAt t x)

theorem hit_iff (p : 3≤t) (l : t≤447) (x : Nat) :
    (∀ i≤t, 0<i → endsAt t i (oddCount i x)) ↔ 2≤x ∧ FirstAt t x := by
  by_cases h : 2≤x
  · rw [and_iff_right h,end_iff h (by omega) l]
  refine iff_of_false ?_ (fun r => h r.1)
  intro f
  have r := f 2 (by omega) (by omega)
  rw [endsAt,ite_eq_right (by omega)] at r
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> revert r <;> decide

theorem drops_by_ranks (u : n≤2^(a+b)) (p : 3≤a+b) (l : a+b≤447) :
    ranked (endsAt (a+b)) a b n=(droppingRows n (a+b)).length := by
  rw [ranked_eq _ u,exactRows,droppingRows]
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,hit_iff p l])

end Collatz.DropScan
