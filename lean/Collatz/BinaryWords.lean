import Collatz.Lift
import Collatz.Sparse.Counting

/-!
# Counting binary classes with many odd steps

For each residue modulo $2^t$, let $h$ count the odd inputs in the first $t$
steps. Assign it weight $a^h b^{t-h}$ (`Modification.binaryWeight`). For
natural $a,b$, the total is exactly $(a+b)^t$
(`Modification.binary_weight_sum`).

The two lifts of a residue modulo $2^{t-1}$ have the same first $t-1$ parities
and opposite last parities. Their weights together multiply the old weight by
$a+b$. Choosing $a>b>0$ gives the words with many odd inputs high weight.
Dividing the total by a lower bound per such word bounds their number.
-/

namespace Collatz.Modification

open Sparse

/-- Only the first t bits of the starting value affect the odd count. -/
theorem binary_odd_mod (x t : Nat) : oddCount t (x % 2^t) = oddCount t x := by
  have e := (walk_lift t (x % 2^t) (x / 2^t)).2
  rw [Nat.mod_add_div] at e
  exact e.symm

/-- At the next bit, either lift gets the one extra odd step.
The other lift keeps exactly the original odd count. -/
theorem binary_lifts (t x : Nat) :
    oddCount (t+1) x = oddCount t x + walk t x % 2 ∧
    oddCount (t+1) (x + 2^t) = oddCount t x + (1 - walk t x % 2) := by
  obtain ⟨eq,ho⟩ := walk_lift t x 1
  simp only [Nat.mul_one] at eq ho
  have par : 3^(oddCount t x) % 2 = 1 := by
    rw [Nat.pow_mod,show 3%2 = 1 from rfl,Nat.one_pow]
  rw [oddCount_add,oddCount_add,ho]
  simp only [oddCount,Nat.add_zero,eq]
  exact ⟨trivial, by omega⟩

private theorem odds_le (t x : Nat) : oddCount t x ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [(binary_lifts t x).1]; omega

/-- Give weight a to each odd step and b to each even step. -/
def binaryWeight (a b t x : Nat) : Nat :=
  a^(oddCount t x) * b^(t - oddCount t x)

private theorem pair_weight (a b t x : Nat) :
    binaryWeight a b (t+1) x + binaryWeight a b (t+1) (x+2^t) =
      binaryWeight a b t x * (a+b) := by
  obtain ⟨e,f⟩ := binary_lifts t x
  have le := odds_le t x
  have sub : t+1 - oddCount t x = t - oddCount t x + 1 := by omega
  have par : walk t x % 2 = 0 ∨ walk t x % 2 = 1 := by omega
  unfold binaryWeight
  rcases par with h | h <;>
    rw [e,f,h] <;>
    simp only [Nat.add_zero,Nat.sub_zero,Nat.sub_self,Nat.succ_sub_succ_eq_sub,sub,
      Nat.pow_succ,Nat.mul_add] <;> ac_rfl

private theorem sum_pairs (a b t n : Nat) :
    ((List.range' 0 n).map (binaryWeight a b (t+1))).sum +
      ((List.range' (0+2^t) n).map (binaryWeight a b (t+1))).sum =
    ((List.range' 0 n).map (binaryWeight a b t)).sum * (a+b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_1_concat,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add]
    rw [Nat.add_mul,Nat.add_comm (2^t) n,← pair_weight]
    simp only [Nat.zero_add] at ih
    omega

/-- Exact binomial law, stated without probabilities or rounding. -/
theorem binary_weight_sum (a b t : Nat) :
    ((List.range' 0 (2^t)).map (binaryWeight a b t)).sum = (a+b)^t := by
  induction t with
  | zero => simp [binaryWeight,oddCount,List.range'_succ]
  | succ t ih =>
    rw [Nat.pow_succ 2,Nat.mul_two,← List.range'_append_1,List.map_append,
        List.sum_append,sum_pairs,ih,Nat.pow_succ]

/-- If every selected entry has weight at least $m$, the total
weight of the list bounds the selected count times $m$. -/
theorem count_by_weight (P : Nat → Prop) [DecidablePred P]
    (W : Nat → Nat) (m : Nat) (lower : ∀ x, P x → m ≤ W x) (xs : List Nat) :
    (xs.filter (fun x => decide (P x))).length * m ≤ (xs.map W).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    by_cases h : P x
    · rw [List.filter_cons_of_pos (p:=fun x => decide (P x)) (a:=x) (decide_eq_true h),List.length_cons,Nat.add_mul,
          Nat.one_mul,Nat.add_comm (W x)]
      exact Nat.add_le_add ih (lower x h)
    · rw [List.filter_cons_of_neg (by simpa using h)]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

private theorem weight_mono {r s n : Nat} (rs : r ≤ s) (sn : s ≤ n) :
    200^r * 117^(n-r) ≤ 200^s * 117^(n-s) := by
  have h := Nat.pow_le_pow_left (show 117 ≤ 200 by decide) (s-r)
  rw [show n-r = (s-r)+(n-s) by omega,Nat.pow_add,← Nat.mul_assoc,
    show 200^s = 200^r * 200^(s-r) by rw [← Nat.pow_add,Nat.add_sub_of_le rs]]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

/-- Use the smallest admissible odd count to lower bound the weight
of every counted input. -/
private theorem weighted_tail (t : Nat) :
    let r := (200*t+316)/317
    countIn (fun x => 200*t ≤ 317*oddCount t x) 0 (2^t) *
      (200^r * 117^(t-r)) ≤ 317^t := by
  intro r
  have lower (x : Nat) (h : 200*t ≤ 317*oddCount t x) :
      200^r * 117^(t-r) ≤ binaryWeight 200 117 t x :=
    weight_mono (by unfold r; omega) (odds_le t x)
  exact Nat.le_trans
    (count_by_weight _ _ _ lower (List.range' 0 (2^t)))
    (Nat.le_of_eq (binary_weight_sum 200 117 t))

set_option exponentiation.threshold 317 in
/-- Raise to the denominator 317 to remove the ceiling. -/
private theorem power_tail (t : Nat) :
    countIn (fun x => 200*t ≤ 317*oddCount t x) 0 (2^t) ^ 317 *
      (200^200 * 117^117)^t ≤ (317^317)^t := by
  let r := (200*t+316)/317
  have e := Nat.pow_le_pow_left (weighted_tail t) 317
  change (_ * (200^r * 117^(t-r)))^317 ≤ _ at e
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_comm t 317] at e
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
  have cmp := weight_mono (r:=200*t) (s:=r*317) (n:=317*t)
    (by unfold r; omega) (by unfold r; omega)
  rw [show 317*t - 200*t = 117*t by omega,
      show 317*t - r*317 = (t-r)*317 by omega] at cmp
  exact Nat.le_trans (Nat.mul_le_mul_left _ cmp) e

set_option exponentiation.threshold 317 in
private theorem ratio :
    (317^317)^20 ≤ 2^(19*317) * (200^200 * 117^117)^20 := by
  decide +kernel

set_option exponentiation.threshold 6340 in
/-- The number of residues with at least 200t/317 odd steps is at most
2^(19t/20). Both sides are raised to the twentieth power. -/
theorem binary_count (t : Nat) :
    countIn (fun x => 200*t ≤ 317*oddCount t x) 0 (2^t) ^ 20 ≤ 2^(19*t) := by
  have e := Nat.pow_le_pow_left (power_tail t) 20
  have q := Nat.pow_le_pow_left ratio t
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul (200^200 * 117^117),
      ← Nat.pow_mul (317^317),Nat.mul_comm 317 20,Nat.mul_comm t 20] at e
  rw [Nat.mul_pow,← Nat.pow_mul (317^317),← Nat.pow_mul 2,← Nat.pow_mul (200^200 * 117^117)] at q
  have p := Nat.le_of_mul_le_mul_right (Nat.le_trans e q)
    (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
  rw [Nat.pow_mul,show 19*317*t = 19*t*317 by omega,Nat.pow_mul] at p
  apply Nat.le_of_not_gt
  intro h
  exact (Nat.not_lt_of_ge p) (Nat.pow_lt_pow_left h (by decide))

end Collatz.Modification
