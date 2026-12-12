import Collatz.Basic

/-!
# A computable rank for reaching 1 or 20 modulo 27

This gives a proof of the hitting property of Monks, Monks, Monks and
Monks, Theorem 6.4. It uses a direct integer decrease, including the
transient residues. The rank may increase when we leave the target.
-/

namespace Collatz

/-- Multiplicity of two for a positive input, extended by zero at zero. -/
def twos (a : Nat) : Nat :=
  if a = 0 then 0 else if a % 2 = 0 then twos (a / 2) + 1 else 0
termination_by a
decreasing_by omega

theorem twos_le (a : Nat) : twos a ≤ a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [twos]
    split
    · omega
    split
    · have := ih (a/2) (by omega)
      omega
    · omega

theorem twos_three (a : Nat) : twos (3*a) = twos a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a = 0
    · subst a
      rfl
    have h3 : 3*a ≠ 0 := by omega
    by_cases he : a % 2 = 0
    · have hd : (3*a)/2 = 3*(a/2) := by omega
      have he' : (3*a)%2 = 0 := by omega
      rw [twos.eq_def (3*a), twos.eq_def a, ite_eq_right h3, ite_eq_right ha, ite_eq_left he', ite_eq_left he,
          hd, ih (a/2) (by omega)]
    · have he' : (3*a)%2 ≠ 0 := by omega
      rw [twos.eq_def (3*a), twos.eq_def a, ite_eq_right h3, ite_eq_right ha, ite_eq_right he', ite_eq_right he]

/-- Weights for a residue in [0,27). The exceptional three weights give
upper bounds only. The other cases include the incoming transient chain. -/
def weight : Nat → Nat
  | 1 | 7 | 19 | 25 => 48
  | 2 | 11 | 14 | 23 => 28
  | 4 | 8 | 17 | 22 => 16
  | 5 | 10 | 16 => 64
  | 13 | 20 | 26 => 4
  | _ => 128

/-- The odd self-loop at residue 26 consumes exactly one factor of two
from x+1. An even input there goes to 13, then to the target. -/
def rank (x : Nat) : Nat :=
  if x % 27 = 20 then 0 else
  if x % 27 = 13 then 1 else
  if x % 27 = 26 then twos (x+1) + 2 else weight (x%27) * x

theorem rank_le {x : Nat} (hx : 0 < x) : rank x ≤ weight (x%27) * x := by
  unfold rank
  split
  · exact Nat.zero_le _
  split
  · rename_i h
    rw [h, show weight 13 = 4 from rfl]
    omega
  split
  · rename_i h
    rw [h, show weight 26 = 4 from rfl]
    have := twos_le (x+1)
    omega
  exact Nat.le_refl _

/-- Parity and the residue of the image are both determined modulo 54. -/
theorem step_mod (x : Nat) : T x % 27 = T (x%54) % 27 := by
  unfold T
  split <;> split <;> omega

/-- The entire finite edge certificate is checked by reduction in the kernel. -/
theorem edges : ∀ i : Fin 54,
    i.val % 27 ≠ 20 → i.val % 27 ≠ 13 → i.val % 27 ≠ 26 →
    (if i.val % 2 = 0 then weight (T i.val % 27) < 2 * weight (i.val % 27)
     else 5 * weight (T i.val % 27) < 3 * weight (i.val % 27)) := by
  decide

theorem weighted_drop {x : Nat} (hx : 1 < x)
    (hs : x%27 ≠ 20) (h13 : x%27 ≠ 13) (h26 : x%27 ≠ 26) :
    weight (T x % 27) * T x < weight (x%27) * x := by
  have e := edges ⟨x%54, Nat.mod_lt x (by decide)⟩
  change (x%54)%27 ≠ 20 → (x%54)%27 ≠ 13 → (x%54)%27 ≠ 26 →
    (if (x%54)%2 = 0 then weight (T (x%54)%27) < 2 * weight ((x%54)%27)
     else 5 * weight (T (x%54)%27) < 3 * weight ((x%54)%27)) at e
  rw [← step_mod, show x%54%27 = x%27 by omega, show x%54%2 = x%2 by omega] at e
  specialize e hs h13 h26
  by_cases he : x%2 = 0
  · rw [ite_eq_left he] at e
    have m := Nat.mul_lt_mul_of_pos_right e (show 0 < x by omega)
    have h : 2 * T x = x := by rw [T, ite_eq_left he]; omega
    have eq : 2 * (weight (T x%27) * T x) = weight (T x%27) * x := by
      rw [Nat.mul_left_comm, h]
    rw [Nat.mul_assoc] at m
    omega
  · rw [ite_eq_right he] at e
    have m := Nat.mul_lt_mul_of_pos_right e (show 0 < x by omega)
    have h : 3 * T x ≤ 5 * x := by rw [T, ite_eq_right he]; omega
    have bound := Nat.mul_le_mul_left (weight (T x%27)) h
    rw [Nat.mul_left_comm, Nat.mul_left_comm (weight (T x%27)) 5] at bound
    rw [Nat.mul_assoc, Nat.mul_assoc] at m
    omega

/-- Every step from a positive input outside {1} ∪ S strictly decreases rank. -/
theorem rank_drop {x : Nat} (hx : 0 < x) (h1 : x ≠ 1) (hs : ¬ InS x) :
    rank (T x) < rank x := by
  unfold InS at hs
  by_cases h13 : x%27 = 13
  · have h : T x % 27 = 20 := by unfold T; split <;> omega
    simp [rank, h, h13]
  by_cases h26 : x%27 = 26
  · by_cases he : x%2 = 0
    · have h : T x % 27 = 13 := by rw [T, ite_eq_left he]; omega
      simp [rank,h,h26]
    · have h : T x % 27 = 26 := by rw [T, ite_eq_right he]; omega
      have hnext : T x + 1 = 3*((x+1)/2) := by rw [T, ite_eq_right he]; omega
      have v : twos (x+1) = twos ((x+1)/2) + 1 := by
        rw [twos.eq_def (x+1), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [rank,h,h26,show (26:Nat) ≠ 20 by decide,show (26:Nat) ≠ 13 by decide,
        ite_false, ite_true,hnext,twos_three]
      omega
  have h := weighted_drop (x:=x) (by omega) hs h13 h26
  exact Nat.lt_of_le_of_lt (rank_le (T_pos hx)) (by simpa [rank,hs,h13,h26] using h)

end Collatz
