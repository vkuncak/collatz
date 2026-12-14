import CollatzAnalysis.ModeCover

/-!
# The cost of arriving early

Write z=3v³, v≥u>1. A path ending l+1 columns before the
deadline can afford to miss d rises only if 3^d<2^(l+1).
Cubing gives 3d≤2(l+1). Thus its tilt and its number of
periods together cost at most 4^(l+1) v^(2l+2). Two of the
l completion factors absorb the extra v². Each remaining
one provides at least (3+u)v².
-/

namespace CollatzAnalysis.Near

open Finset

noncomputable def ratio (u : ℝ) := 4/(3+u)

theorem ratio_range {u : ℝ} (p : 1<u) : 0<ratio u ∧ ratio u<1 := by
  rw [ratio]
  exact ⟨by positivity,(div_lt_one (by linarith)).mpr (by linarith)⟩

theorem missed {a l h : ℕ} (p : 3^h<2^(l+1)*3^a) : 3^(h-a)<2^(l+1) := by
  rcases le_total a h with e|e
  · apply Nat.lt_of_mul_lt_mul_right (a:=3^a)
    rwa [← pow_add,Nat.sub_add_cancel e]
  rw [Nat.sub_eq_zero_of_le e,pow_zero]
  exact Nat.one_lt_pow (by omega) (by decide)

theorem cost_exponent {l d : ℕ} (p : 3^d<2^(l+1)) : d≤l ∧ 3*d≤2*(l+1) := by
  have a := p.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have b : 3^(3*d)<3^(2*(l+1)) := by
    rw [mul_comm 3 d,pow_mul,pow_mul]
    refine (Nat.pow_lt_pow_left p (by decide : 3≠0)).trans_le ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact ⟨Nat.le_of_not_gt fun h =>
    a.not_ge (Nat.pow_le_pow_right (by decide) h), Nat.le_of_not_gt fun h =>
    b.not_ge (Nat.pow_le_pow_right (by decide) h.le)⟩

theorem pay {u v : ℝ} (p : 1≤u) (v0 : u≤v) {l d : ℕ} (q : 3^d<2^(l+1)) :
    (2:ℝ)^(l+1)*(3*v^3)^d ≤ (3+u)^2*ratio u^l*(1+3*v^3)^l := by
  have f : 1≤v := p.trans v0
  have g : 0<v := by linarith
  have k : 0<u := by linarith
  have z : 0<3*v^3 := by positivity
  have ⟨a,r⟩ := cost_exponent q
  rw [ratio,div_pow,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  match l with
  | 0 =>
    have : d=0 := by omega
    rw [this]
    norm_num
    nlinarith
  | 1 =>
    have l := (pow_le_pow_right₀ (show 1≤1+3*v^3 by linarith) a)
    have b : (3*v^3)^d ≤ 1+3*v^3 :=
      (pow_le_pow_left₀ z.le (by linarith : 3*v^3≤1+3*v^3) d).trans (by simpa using l)
    rw [pow_one,pow_one,pow_one]
    calc
      _ ≤ 2^(1+1)*(1+3*v^3)*(3+u) := by gcongr
      _ ≤ _ := by
        have s := mul_le_mul_of_nonneg_right
          (show (4:ℝ)*(3+u)≤(3+u)^2*4 by nlinarith) (show 0≤1+3*v^3 by positivity)
        convert s using 1
        ring
  | l+2 =>
    have b : (3+u)*v^2≤1+3*v^3 := by
      have c := mul_nonneg (sq_nonneg (v-1)) (show 0≤2*v+1 by linarith)
      nlinarith [mul_le_mul_of_nonneg_right v0 (sq_nonneg v)]
    have y : (2:ℝ)^(l+2+1)*(3*v^3)^d ≤ 4^(l+2+1)*v^(2*(l+2+1)) := by
      rw [mul_pow,← pow_mul]
      have t : (3:ℝ)^d≤2^(l+2+1) := by exact_mod_cast q.le
      rw [show (4:ℝ)=2*2 by norm_num,mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul t (pow_le_pow_right₀ f r) (by positivity) (by positivity)) (by positivity)
    have x : (3*v^3)^2*((3+u)*v^2)^l ≤ (1+3*v^3)^(l+2) := by
      rw [pow_add,mul_comm]
      gcongr
      linarith
    calc
      _ ≤ 4^(l+2+1)*v^(2*(l+2+1))*(3+u)^(l+2) := by gcongr
      _ = (4/9)*((3+u)^2*4^(l+2)*((3*v^3)^2*((3+u)*v^2)^l)) := by
        rw [pow_mul,mul_pow (3+u) (v^2)]
        ring
      _ ≤ _ := by
        have w := mul_le_mul_of_nonneg_left x (by positivity : 0≤(3+u)^2*4^(l+2))
        exact le_trans (mul_le_of_le_one_left (by positivity) (by norm_num)) w

def Steep (m h : ℕ) (u : ℝ) : Prop := h≤m ∧ 3*u^3*(m-h:ℝ)≤h

theorem Steep.thirds {m h : ℕ} {u : ℝ} (e : Steep m h u) (p : 1≤u) : 3*m≤4*h := by
  have l : (h:ℝ)≤m := by exact_mod_cast e.1
  have w := mul_le_mul_of_nonneg_right (one_le_pow₀ p (n:=3)) (sub_nonneg.mpr l)
  exact_mod_cast (show 3*(m:ℝ)≤4*h by linarith [e.2])

theorem one_column {m i l h : ℕ} {u : ℝ} (p : 1<u) (e : Steep m h u)
    (r : i+l=m) : (2:ℝ)^(l+1)*(∑ s ∈ eligible i l h, (i.choose s:ℝ)) ≤
      2*(3+u)^2*(m.choose h:ℝ)*((l+1)*ratio u^l) := by
  have r0 := (ratio_range p).1
  by_cases q : (eligible i l h).Nonempty
  · let a := (eligible i l h).min' q
    have m0 : a ∈ eligible i l h := min'_mem _ _
    obtain ⟨v,t,g⟩ := choose_odds p.le e.1 e.2
    let z := 3*v^3
    have z1 : 2≤z := by
      have := one_le_pow₀ (p.le.trans t) (n:=3)
      unfold z
      linarith
    have z0 : 0<z := g.pos
    have k : (∑ s ∈ eligible i l h, (i.choose s:ℝ)) * (1+z)^l * z^a ≤
        2*((l+1)*(m.choose h:ℝ)*z^h) :=
      g.tail z1 r (a:=a) fun _ f => min'_le _ _ f
    have u₁ : (2:ℝ)^(l+1)*z^h ≤ (3+u)^2*ratio u^l*(1+z)^l*z^a := by
      have y : (2:ℝ)^(l+1)*z^(h-a) ≤ (3+u)^2*ratio u^l*(1+z)^l :=
        pay p.le t (missed (mem_filter.mp m0).2)
      apply le_trans _ (mul_le_mul_of_nonneg_right y (by positivity))
      rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
    apply le_of_mul_le_mul_right _ (by positivity : 0<(1+z)^l*z^a)
    have w := mul_le_mul_of_nonneg_left k (by positivity : 0≤(2:ℝ)^(l+1))
    convert w.trans (show (2:ℝ)^(l+1)*(2*((l+1)*(m.choose h:ℝ)*z^h)) ≤
        2*(3+u)^2*(m.choose h:ℝ)*((l+1)*ratio u^l)*((1+z)^l*z^a) from
      by
        convert mul_le_mul_of_nonneg_left u₁ (by positivity : 0≤2*(l+1)*(m.choose h:ℝ))
          using 1 <;> ring) using 1
    ring
  rw [not_nonempty_iff_eq_empty.mp q,sum_empty,mul_zero]
  positivity

theorem candidates_le (b : ℕ) {m i l h : ℕ} {u : ℝ} (p : 1<u) (e : Steep m h u)
    (r : i+l=m) :
    ((candidates b i l h).card:ℝ) ≤ 2*(3+u)^2*b*m.choose h*((l+1)*ratio u^l) := by
  have w := Nat.cast_le (α:=ℝ) |>.mpr (candidates_size b i l h)
  push_cast at w
  apply w.trans
  rw [mul_assoc]
  convert mul_le_mul_of_nonneg_left (one_column p e r) (by positivity : 0≤(b:ℝ)) using 1
  ring

end CollatzAnalysis.Near
