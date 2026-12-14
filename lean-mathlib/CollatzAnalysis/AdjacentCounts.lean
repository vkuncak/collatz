import CollatzAnalysis.CountLeading

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Exactly how many differences remove the last-step correction?

For d=b+2 falls, one difference of the distinct count gives
the preceding layer at the same clock, less the overlap.
Further differences remove that correction precisely when
their order is strictly greater than its degree b/4.
-/

def countValues (d h : ℕ) : ℚ := (heights d h).card

def commonCount (b h : ℕ) : ℚ := (overlap (b+1) h).card

theorem count_difference (b e h : ℕ) :
    diff (e+1) (countValues (b+2)) h + diff e (commonCount b) h =
      diff e (countValues (b+1)) (h+1) := by
  induction e generalizing h with
  | zero =>
    rw [diff_step,diff_zero,diff_zero,diff_zero]
    unfold countValues commonCount
    have u : ((heights (b+2) (h+1)).card:ℚ) + (overlap (b+1) h).card =
        (heights (b+1) (h+1)).card + ((heights (b+2) h).card:ℚ) := by
      exact_mod_cast count_last (b+1) h
    linarith
  | succ e ih =>
    rw [diff_step (e+1),diff_step e (commonCount b),diff_step e (countValues (b+1))]
    linarith [ih h,ih (h+1)]

theorem collapse_layer {b e h : ℕ} (u : threshold (b+2) ≤ h) (r : b/4<e) :
    diff (e+1) (countValues (b+2)) h = diff e (countValues (b+1)) (h+1) := by
  obtain ⟨P,g,_,p⟩ := intersection_degree b
  have z : diff e (commonCount b) h = 0 := diff_beyond p (g.trans_lt r) u
  simpa only [z,add_zero] using count_difference b e h

theorem top_positive {b h : ℕ} (u : threshold (b+2) ≤ h) :
    0 < diff (b/4) (commonCount b) h := by
  obtain ⟨P,g,s,p⟩ := intersection_degree b
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le u
  have z : ∀ n : ℕ, P.eval (n:ℚ)=commonCount b (threshold (b+2)+n) := p
  rw [← g,← eval_diff z,Polynomial.fwdDiff_iter_degree_eq_factorial]
  simp only [Pi.smul_apply,Pi.natCast_apply,smul_eq_mul]
  exact mul_pos s (by exact_mod_cast Nat.factorial_pos _)

theorem diff_later {f : ℕ → ℚ} {S e k : ℕ} (p : ∀ h, S≤h → diff e f h=0) (le : e≤k) :
    ∀ h, S≤h → diff k f h=0 := by
  induction k, le using Nat.le_induction with
  | base => exact p
  | succ k _ ih =>
    intro h t
    rw [diff_step,ih _ (by omega),ih h t,sub_zero]

theorem adjacent_iff (b e : ℕ) :
    (∃ S, ∀ h, S≤h →
      diff (e+1) (countValues (b+2)) h = diff e (countValues (b+1)) (h+1)) ↔ b/4<e := by
  constructor
  · rintro ⟨S,p⟩
    by_contra! le
    have z : ∀ h, S≤h → diff e (commonCount b) h=0 := by
      intro h t
      linarith [p h t,count_difference b e h]
    have n := diff_later z le (S+threshold (b+2)) (by omega)
    exact (top_positive (by omega : threshold (b+2) ≤ S+threshold (b+2))).ne n.symm
  · exact fun r => ⟨threshold (b+2),fun _ u => collapse_layer u r⟩

theorem adjacent_clock {d j : ℕ} (pos : 1≤d) (le : j≤d) :
    (∃ S, ∀ h, S≤h →
      diff (d+1-j) (countValues (d+1)) h = diff (d-j) (countValues d) (h+1)) ↔
      4*j ≤ 3*d := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le pos
  rw [add_comm 1 b,show b+1+1-j=b+1-j+1 by omega,adjacent_iff]
  omega

theorem same_clock {d j m h : ℕ} (pos : 1≤m) (enough : 4*j≤3*m)
    (le : m≤d) (large : threshold d ≤ h) :
    diff (d-j) (countValues d) h =
      diff (m-j) (countValues m) (h+(d-m)) := by
  induction d, le using Nat.le_induction generalizing h with
  | base => simp
  | succ d md ih =>
    have l := (threshold_mono (Nat.le_succ d)).trans large
    have z : diff (d+1-j) (countValues (d+1)) h =
        diff (d-j) (countValues d) (h+1) := by
      obtain ⟨b,w⟩ := Nat.exists_eq_add_of_le (show 1≤d by omega)
      rw [add_comm] at w
      subst d
      rw [show b+1+1-j=b+1-j+1 by omega]
      exact collapse_layer large (by omega)
    rw [z,ih (h:=h+1) (by omega),show h+1+(d-m)=h+(d+1-m) by omega]

theorem universal_clock {m j : ℕ} (pos : 1≤m) (le : j≤m) :
    (∀ d, m≤d → ∀ h, threshold d≤h →
      diff (d-j) (countValues d) h = diff (m-j) (countValues m) (h+(d-m))) ↔
      4*j≤3*m := by
  constructor
  · intro p
    apply (adjacent_clock pos le).mp
    refine ⟨threshold (m+1),fun h t => ?_⟩
    simpa using p _ (Nat.le_succ m) h t
  · exact fun e _ g _ u => same_clock pos e g u

end

end CollatzAnalysis.Collisions
