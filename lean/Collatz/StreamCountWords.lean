import Collatz.StreamJump

/-!
# From counts of words back to ordinary digits

A complete binary block contains one address for every
parity word. We check that the counts just computed with
multipliers $A/B=3^h/2^d$ are exactly the answers of
[Chapter 75](Chapter75.html) (`Survival.number`).

The same correspondence gives a second product rule. At
a peak every earlier height is lower and every later one
is lower. With $i$ steps before the peak and $n$ steps
afterwards, we need every nonempty suffix of $L$ to be positive
and every nonempty suffix of $R$ to be negative. Individual
steps of both kinds can occur within either word.

Therefore the number with peak at time $i$ is the number
of positive paths of length $i$ times the number of negative
paths of length $n$. By symmetry this counts the starts with
exactly $i$ later points above the starting height too.
-/

namespace Collatz.OrderWalk

open ResidueProduct DropScan

def negativeAll (i : Nat) := count i (fun w => decide (Pure false w))

theorem addresses (k : Nat) :
    ((fullWords k).map address).Perm (List.range (2^k)) := by
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr
  · intro x
    rw [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨w,h,rfl⟩
      have e := (full_iff ..).mp h
      exact e ▸ address_lt w
    · intro l
      obtain ⟨w,e,f⟩ := word_of_size l
      exact ⟨w,(full_iff ..).mpr e,f⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (all_nodup k)
    intro x y a b ne same
    exact ne (address_inj (((full_iff ..).mp a).trans ((full_iff ..).mp b).symm) same)

theorem counted (r d h : Nat) : nonnegative r (3^h) (2^d)=Survival.number r d h := by
  rw [← Survival.count_eq r d h 1 0 (by decide),Survival.count,← (addresses r).countP_eq,
    List.countP_map,nonnegative,count]
  apply List.countP_congr
  intro w l
  have len := (full_iff ..).mp l
  simp only [Function.comp_apply,Nat.one_mul,Nat.add_zero,decide_eq_true_eq,Survival.spec]
  rw [← len,Closed,Survival.Safe]
  refine forall_congr' fun j => forall_congr' fun fit => ?_
  rw [Survival.Good,Nat.pow_add,Nat.pow_add,prefix_address w fit]

theorem no_low (w : Word) : (sides w).2.length=0 ↔ Pure true w := by
  rw [(count_sides w).2,pure_iff,List.countP_eq_zero]
  simp

theorem no_high (w : Word) : (sides w).1.length=0 ↔ Pure false w := by
  rw [(count_sides w).1,pure_iff,List.countP_eq_zero]
  simp

theorem peak_count (sep : PowerGap.Separation) {N : Nat} (pos : 0<N) (i n : Nat) :
    number N (i+n) i 0 (fun _ => true)=positivePaths i*negativeAll n := by
  rw [number,rows,← List.countP_eq_length_filter,← (addresses (i+n)).countP_eq,List.countP_map,
    positivePaths,negativeAll,count,count]
  apply product
  intro L R l r
  have e : (path L R).length=i+n := by rw [size,l,r]
  simp only [Function.comp_apply,Bool.true_and,decide_eq_true_eq]
  rw [← e,← l,rank_eq sep pos,new_time,place,Nat.add_eq_zero_iff,no_high,no_low,and_comm]

theorem occupation (sep : PowerGap.Separation) {N : Nat} (pos : 0<N) (i n : Nat) :
    number N (i+n) 0 i (fun _ => true)=positivePaths i*negativeAll n := by
  rw [symmetry sep pos (Nat.zero_le _) (Nat.le_add_right i n),peak_count sep pos]

end Collatz.OrderWalk
