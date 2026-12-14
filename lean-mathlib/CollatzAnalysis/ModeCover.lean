import CollatzAnalysis.HighCover

/-!
# A tilted row of Pascal's triangle

Tilt by odds z so that h is a mode of row m. Complete each
earlier word in all possible ways. Splitting completions by
the number of added rises costs a factor of only l+1 for
l missing letters. The estimate works even at h=m.
-/

namespace CollatzAnalysis.Near

open Finset

structure Mode (m h : ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  left : (h:ℝ) ≤ z * (m+1-h)
  right : z * (m-h : ℝ) ≤ h

noncomputable def term (z : ℝ) (n k : ℕ) := (n.choose k : ℝ)*z^k

theorem adjacent (z : ℝ) (n k : ℕ) :
    term z n (k+1)*(k+1:ℝ) = term z n k*(z*(n-k:ℝ)) := by
  have e : ((n:ℝ)+1)*n.choose k = ((n+1).choose (k+1):ℝ)*(k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [Nat.choose_succ_succ,Nat.cast_add] at e
  rw [term,term,pow_succ]
  linear_combination -(z^k*z)*e

theorem Mode.maximal {m h : ℕ} {z : ℝ} (p : Mode m h z) (k : ℕ) :
    term z m k ≤ term z m h := by
  have z0 := p.pos
  have nd (j : ℕ) : 0≤term z m j := by unfold term; positivity
  rcases le_total k h with a|a
  · induction a using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j e ih =>
      apply le_trans _ ih
      have u : (j:ℝ)+1≤h := by exact_mod_cast (show j+1≤h from e)
      apply le_of_mul_le_mul_right _ (by positivity : 0<(j:ℝ)+1)
      rw [adjacent]
      exact mul_le_mul_of_nonneg_left
        (u.trans (p.left.trans (mul_le_mul_of_nonneg_left (by linarith) z0.le))) (nd j)
  induction k, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j e ih =>
    apply le_trans _ ih
    have u : (h:ℝ)≤j := by exact_mod_cast e
    apply le_of_mul_le_mul_right _ (by positivity : 0<(j:ℝ)+1)
    rw [adjacent]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (by linarith : (m:ℝ)-j≤m-h) z0.le).trans
        (p.right.trans (by linarith))) (nd j)

theorem choose_pair (i s l j : ℕ) : i.choose s*l.choose j ≤ (i+l).choose (s+j) := by
  induction l generalizing j with
  | zero => cases j <;> simp
  | succ l ih =>
    cases j with
    | zero =>
      rw [Nat.add_succ,Nat.choose_zero_right,mul_one,Nat.add_zero]
      exact Nat.choose_le_choose s (by omega)
    | succ j =>
      rw [Nat.add_succ i l,Nat.add_succ s j,Nat.choose_succ_succ,Nat.choose_succ_succ,mul_add]
      exact Nat.add_le_add (ih j) (ih (j+1))

theorem Mode.complete {m h : ℕ} {z : ℝ} (p : Mode m h z)
    {i l : ℕ} (e : i+l=m) (s : ℕ) :
    (i.choose s:ℝ)*z^s*(1+z)^l ≤ (l+1)*(m.choose h:ℝ)*z^h := by
  have z0 := p.pos
  rw [add_comm (1:ℝ) z,add_pow,mul_sum]
  calc
    _ ≤ ∑ _j ∈ range (l+1), term z m h := by
      refine sum_le_sum fun j _ => le_trans ?_ (p.maximal (s+j))
      have b : (i.choose s:ℝ)*l.choose j ≤ m.choose (s+j) := by
        rw [← e]
        exact_mod_cast choose_pair i s l j
      rw [term,one_pow,mul_one]
      convert mul_le_mul_of_nonneg_right b (by positivity : 0≤z^(s+j)) using 1
      rw [pow_add]
      ring
    _ = _ := by simp [term,mul_assoc]

theorem few_terms {z D : ℝ} (p : 2≤z) (q : 0≤D) (f : ℕ → ℝ)
    (E : Finset ℕ) (a : ℕ) (low : ∀ s ∈ E, a≤s) (high : ∀ s ∈ E, f s*z^s≤D) :
    (∑ s ∈ E, f s)*z^a ≤ 2*D := by
  induction E using Finset.strongInductionOn generalizing a with
  | _ E ih =>
    by_cases h : E.Nonempty
    · let j := E.min' h
      have u : j ∈ E := E.min'_mem h
      have l : ∀ s ∈ E.erase j, j+1≤s := by
        intro s v
        obtain ⟨ne,t⟩ := mem_erase.mp v
        exact Nat.lt_of_le_of_ne (min'_le _ _ t) (Ne.symm ne)
      have c := ih _ (erase_ssubset u) (j+1) l (fun s e => high s (mem_of_mem_erase e))
      rw [pow_succ,← mul_assoc] at c
      have d : (∑ s ∈ E.erase j, f s)*z^j ≤ D := by nlinarith [mul_le_mul_of_nonneg_right p q]
      have e := high j u
      have x : (∑ s ∈ E, f s)*z^j ≤ 2*D := by
        rw [← add_sum_erase _ f u,add_mul]
        linarith
      have hz : 1≤z := by linarith
      have t := pow_le_pow_right₀ hz (low j u)
      rcases le_total 0 (∑ s ∈ E, f s) with v|v
      · exact (mul_le_mul_of_nonneg_left t v).trans x
      exact (mul_nonpos_of_nonpos_of_nonneg v (pow_nonneg (by linarith) _)).trans (by positivity)
    simp [not_nonempty_iff_eq_empty.mp h,q]

theorem Mode.tail {m h : ℕ} {z : ℝ} (p : Mode m h z) (pz : 2≤z)
    {i l : ℕ} (e : i+l=m) {a : ℕ} (low : ∀ s ∈ eligible i l h, a≤s) :
    (∑ s ∈ eligible i l h, (i.choose s:ℝ)) * (1+z)^l * z^a ≤
      2*((l+1)*(m.choose h:ℝ)*z^h) := by
  have z0 := p.pos
  rw [sum_mul]
  apply few_terms pz (by positivity) _ _ _ low
  intro s _
  rw [mul_right_comm]
  exact p.complete e s

theorem choose_odds {m h : ℕ} {u : ℝ} (p : 1≤u)
    (le : h≤m) (q : 3*u^3*(m-h : ℝ)≤h) :
    ∃ v : ℝ, u≤v ∧ Mode m h (3*v^3) := by
  have k : 0<u := by linarith
  obtain ⟨z,r,o⟩ : ∃ z : ℝ, 3*u^3 ≤ z ∧ Mode m h z := by
    by_cases a : h=m
    · subst h
      refine ⟨3*u^3+m,by simp,by constructor <;> first | positivity | simp [show 0≤u by linarith]⟩
    have l : 0<(m:ℝ)-h := sub_pos.mpr (by exact_mod_cast (show h<m by omega))
    have d := (le_div_iff₀ l).mpr q
    have g : 0 < (h:ℝ)/(m-h) := lt_of_lt_of_le (by positivity) d
    exact ⟨_,d,g,by
      calc
        (h:ℝ) = (h:ℝ)/(m-h)*(m-h) := (div_mul_cancel₀ _ l.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) g.le,
      (div_mul_cancel₀ _ l.ne').le⟩
  let v := (z/3)^((3:ℝ)⁻¹)
  have t : v^3=z/3 := by
    have y := o.pos
    simpa [v] using Real.rpow_inv_natCast_pow (show 0≤z/3 by positivity) (by decide : (3:ℕ)≠0)
  have f : 3*v^3=z := by linarith
  refine ⟨v,?_,by rwa [f]⟩
  have g := o.pos
  have vp : 0≤v := by unfold v; positivity
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) vp (by linarith : u^3≤v^3)

end CollatzAnalysis.Near
