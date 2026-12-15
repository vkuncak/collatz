import Collatz.DropClasses

/-!
# Three different counts at 64 bits

Of the 64-bit residues, 27,542,195,013,871,668 are
still waiting at 64. Keep the low 64 bits and let the
higher ones vary. At step 73 there are two possibilities
for these classes (`DropScan.classified64`).

| Status through step 73 | Number of low parts |
|---|---:|
| Every lift waits | 757,930,439,168,126 |
| Both outcomes occur arbitrarily high | 26,784,264,574,703,542 |

Indeed $3^{46}<2^{73}<3^{47}$. Having 47 or more
odd inputs in the first 64 steps is equivalent to
having at most 17 falls. The same cutoff is enforced
by the old record test (`BandRecord.Room`) at
parameter 47. Reusing that count avoids a new
enumeration.

For the actual table $0\le v<2^{64}$ only the lift
$m=0$ matters. We cannot ignore a class just because
some higher lift drops. We will now use every bit
available in a **finite** range of lifts.
-/

namespace Collatz.DropScan

open WordGrowth BandRecord

def fixedRows (d t : Nat) := (waitingRows d).filter fun x => decide (2^t<3^oddCount d x)

def mixedRows (d t : Nat) := (waitingRows d).filter fun x => !decide (2^t<3^oddCount d x)

theorem waiting64 (x : Nat) : x∈waitingRows 64 ↔ x<2^64 ∧ Growing 64 x := by
  rw [waiting_tree (by decide) (fun v h i m => timely447 v h i (by omega)),tree_eq]
  simp [List.mem_range',late_possible (by decide : 0<64) (Nat.le_refl 64)]

theorem fixed64 (x : Nat) : x∈fixedRows 64 73 ↔ x<2^64 ∧ AllWait 64 73 x := by
  rw [fixedRows,List.mem_filter,waiting64,decide_eq_true_eq,and_assoc,
    all_wait_iff (by decide) (by decide)]

theorem mixed64 (x : Nat) : x∈mixedRows 64 73 ↔ x<2^64 ∧ CanWait 64 73 x ∧ CanDrop 64 73 x := by
  rw [mixedRows,List.mem_filter,waiting64,and_assoc,mixed_iff (by decide) (by decide)]
  have := unequal (by decide : 0<73) (oddCount 64 x)
  simp only [Bool.not_eq_true',decide_eq_false_iff_not]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

theorem split_at_47 (x : Nat) : 2^73<3^oddCount 64 x ↔ Room 47 (falls 64 x) := by
  have z := split_count 64 x
  unfold Room
  by_cases h : 47≤oddCount 64 x
  · exact iff_of_true (Nat.lt_of_lt_of_le (by decide : 2^73<3^47)
      (Nat.pow_le_pow_right (by decide) h)) (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : falls 64 x≤17)))
          (by decide))
  exact iff_of_false (Nat.not_lt_of_ge (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (by omega : oddCount 64 x≤46)) (by decide)))
    (Nat.not_lt_of_ge (Nat.le_trans (by decide : 3^47≤3^18*2^47)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))))

private theorem split_length (w : List Nat) (p : Nat→Bool) :
    (w.filter p).length+(w.filter (fun x => !p x)).length=w.length := by
  induction w with
  | nil => rfl
  | cons y w ih => cases e : p y <;> simp [List.filter,e] <;> omega

theorem split_lengths (d t : Nat) :
    (fixedRows d t).length+(mixedRows d t).length=(waitingRows d).length := by
  let p : Nat→Bool := fun x => decide (2^t<3^oddCount d x)
  exact split_length (waitingRows d) p

private theorem counts (d t u v : Nat) (w : (waitingRows d).length=u)
    (f : (fixedRows d t).length=v) :
    (fixedRows d t).length=v ∧ (mixedRows d t).length=u-v := by
  have := split_lengths d t
  omega

theorem classified64 : (fixedRows 64 73).length=757930439168126 ∧
    (mixedRows 64 73).length=26784264574703542 := by
  have f : fixedRows 64 73=tree 47 64 := by
    rw [fixedRows,waiting_tree (by decide) (fun v h i m => timely447 v h i (by omega)),
      tree_eq,tree_eq,List.filter_filter]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,split_at_47,
      late_possible (by decide : 0<64) (Nat.le_refl 64)]
    unfold Possible
    exact and_comm
  have c : (fixedRows 64 73).length=757930439168126 := by
    rw [f,← count64.2,sizeAt_eq,starts,List.length_map]
  exact counts 64 73 27542195013871668 757930439168126 survivors64 c

end Collatz.DropScan
