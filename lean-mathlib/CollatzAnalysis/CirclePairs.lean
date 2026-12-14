import CollatzAnalysis.CircleSmooth

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# Pair counting for affine images

Work modulo a power of two M. Choose D dividing M, also a
power of two. Two inputs in different residue classes modulo D
hit a window of length D with exactly the independent probability
when we average over *all* multipliers and translations. For a
pair in the same class we use just the probability of one hit.
-/

variable {M D : ℕ} [NeZero M] {α : Type}

theorem solve_step {l m x y : ℕ} (hm : m≤l) (hl : M = 2^l)
    (hd : D = 2^m) (h : x%D ≠ y%D) :
    ∃ b : ZMod M, b*((x:ZMod M)-(y:ZMod M)) = (D:ZMod M) := by
  let δ := (x:ZMod M)-(y:ZMod M)
  have h₁ : D ∣ M := by rw [hd,hl]; exact pow_dvd_pow 2 hm
  have h₂ : ¬ D ∣ δ.val := by
    intro r
    have e : x ≡ y+δ.val [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val]
      unfold δ
      ring
    apply h
    exact (e.of_dvd h₁).trans (by rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd r,
      add_zero,Nat.mod_mod])
  have h₃ : δ.val.gcd M ∣ D := by
    have u := Nat.gcd_dvd_right δ.val M
    have u := u.trans (dvd_of_eq hl)
    obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp u
    rcases le_total k m with a|a
    · rw [e,hd]
      exact pow_dvd_pow _ a
    exact (h₂ (dvd_trans (by rw [hd,e]; exact pow_dvd_pow _ a)
      (Nat.gcd_dvd_left _ M))).elim
  obtain ⟨c,hc⟩ := h₃
  have q := congrArg (fun a : ℤ => (a : ZMod M)) (Nat.gcd_eq_gcd_ab δ.val M)
  push_cast at q
  rw [ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val] at q
  use (δ.val.gcdA M : ZMod M) * (c:ZMod M)
  rw [hc,Nat.cast_mul,q]
  change _ * δ = _
  ring

def pair (D : ℕ) (x y : ZMod M) :=
  (flat M).mean fun a => (flat M).mean fun s =>
    arc D (s+a*x)*arc D (s+a*y)

theorem pair_le (h : D ≤ M) (x y : ZMod M) : pair D x y ≤ D/(M:ℝ) := by
  apply Law.le
  intro a _
  apply (Law.mono (flat M) (g:=fun s => arc D (s+a*x))
    fun s _ => mul_le_of_le_one_right (arc_ge ..) (arc_le ..)).trans_eq
  rw [translate _ (arc D),arc_mean h]

theorem pair_exact (h : D ≤ M) (x y b : ZMod M) (e : b*(x-y) = (D:ZMod M)) :
    pair D x y = (D/(M:ℝ))^2 := by
  have move (a : ZMod M) :
      (flat M).mean (fun s => arc D (s+a*x)*arc D (s+a*y)) =
        (flat M).mean (fun s => arc D (s+a*(x-y))*arc D s) := by
    rw [← translate (-(a*y)) (fun s => arc D (s+a*x)*arc D (s+a*y))]
    apply Law.cong
    intro s _
    rw [show s+ -(a*y)+a*x = s+a*(x-y) by ring,neg_add_cancel_right]
  simp only [pair,move]
  rw [Law.exchange]
  simp only [Law.rmul,spread h _ b e,Law.lmul,arc_mean h,sq]

theorem window_square (L : Law α) (f : α → ZMod M) (D : ℕ) :
    (flat M).mean (fun a => (flat M).mean fun s => window L f D a s ^ 2) =
      L.mean fun x => L.mean fun y => pair D (f x) (f y) := by
  have p (a s : ZMod M) : window L f D a s ^ 2 =
      L.mean fun x => L.mean fun y => arc D (s+a*f x)*arc D (s+a*f y) := by
    simp only [Law.lmul,Law.rmul,sq,window]
  simp only [p,pair]
  have e (g : ZMod M → α → α → ℝ) :
      (flat M).mean (fun s => L.mean fun x => L.mean (g s x)) =
        L.mean fun x => L.mean fun y => (flat M).mean fun s => g s x y := by
    rw [Law.exchange]
    exact Law.cong _ fun x _ => Law.exchange _ _ _
  simp only [e]

theorem deviation_pair (L : Law α) (f : α → ZMod M) (h : D ≤ M) :
    (flat M).mean (fun a => deviation L f D a ^ 2) ≤
      (L.mean fun x => L.mean fun y => pair D (f x) (f y)) - (D/(M:ℝ))^2 := by
  rw [← window_square,← Law.const (flat M) ((D/(M:ℝ))^2),← Law.sub]
  apply Law.mono
  intro a _
  have e := (flat M).sq_le (fun s => |window L f D a s - D/(M:ℝ)|)
  simp only [sq_abs,sub_sq,Law.add,Law.sub,Law.rmul,Law.lmul,Law.const,window_mean L f h] at e
  unfold deviation
  linarith

theorem single_class (L : Law α) (f : α → ℕ)
    {B : ℝ} {K : ℕ} (hd : 0 < D) (bound : ∀ y ∈ L.support, f y < K*D)
    (inj : Set.InjOn f L.support) (hB : 0≤B) (atom : ∀ y ∈ L.support, L.mass y ≤ B)
    (x : α) :
    L.mean (fun y => if f x%D = f y%D then 1 else 0) ≤ K * B := by
  let S := L.support.filter fun y => f x%D = f y%D
  have card : S.card ≤ K := by
    have c : S.card ≤ (range K).card := by
      apply card_le_card_of_injOn (fun y => f y/D)
      · intro y hy
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (bound y (mem_filter.mp hy).1))
      intro y hy z hz e
      obtain ⟨a,p⟩ := mem_filter.mp hy
      obtain ⟨b,q⟩ := mem_filter.mp hz
      apply inj a b
      calc
        _ = f y%D+D*(f y/D) := (Nat.mod_add_div _ _).symm
        _ = f z%D+D*(f z/D) := by rw [← p,q,show f y/D=f z/D from e]
        _ = f z := Nat.mod_add_div _ _
    simpa only [card_range] using c
  simp only [Law.mean,mul_ite,mul_one,mul_zero,← sum_filter]
  change ∑ y ∈ S, L.mass y ≤ _
  exact (sum_le_card_nsmul _ _ B (fun y hy => atom y (mem_filter.mp hy).1)).trans
    (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) hB)

theorem deviation_bound (L : Law α) (f : α → ℕ)
    {l m K : ℕ} (hm : m ≤ l) (hl : M = 2^l) (hd : D = 2^m) (e : M = K*D)
    (bound : ∀ y ∈ L.support, f y < M) (inj : Set.InjOn f L.support)
    {B : ℝ} (hB : 0 ≤ B) (atom : ∀ y ∈ L.support, L.mass y ≤ B) :
    (flat M).mean (fun a => deviation L (fun y => (f y:ZMod M)) D a ^ 2) ≤ B := by
  have pos : 0 < D := by rw [hd]; positivity
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have le : D ≤ M := by rw [hl,hd]; exact Nat.pow_le_pow_right (by decide) hm
  apply (deviation_pair L (fun y => (f y:ZMod M)) le).trans
  rw [sub_le_iff_le_add,add_comm]
  apply Law.le
  intro x _
  let r := D/(M:ℝ)
  have w (y : α) : pair D (f x:ZMod M) (f y:ZMod M) ≤
      r^2 + r * (if f x%D = f y%D then 1 else 0) := by
    split
    · rw [mul_one]
      exact (pair_le le _ _).trans (le_add_of_nonneg_left (sq_nonneg _))
    rename_i neq
    obtain ⟨b,h⟩ := solve_step (M:=M) hm hl hd neq
    rw [pair_exact le _ _ b h,mul_zero,add_zero]
  apply (L.mono (fun y _ => w y)).trans
  rw [L.add,L.const,L.lmul]
  apply add_le_add (le_refl _)
  apply (mul_le_mul_of_nonneg_left
    (single_class L f pos (fun y hy => (bound y hy).trans_eq e) inj hB atom x)
    (show 0≤r by unfold r; positivity)).trans_eq
  unfold r
  rw [← mul_assoc,div_mul_eq_mul_div,mul_comm (D:ℝ),← Nat.cast_mul,← e,
    div_self (by positivity : (M:ℝ)≠0),one_mul]

end

end CollatzAnalysis.Mixing
