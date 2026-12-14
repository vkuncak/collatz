import CollatzAnalysis.CircleAverages

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# Smoothing an interval uniformly in the translation

Measure an interval indirectly by sliding a shorter window of
length D past the data. This costs D/M at the boundary. The
remaining cost involves the average discrepancy of the short
windows, even when an adversary picks the translation after
seeing the multiplier.
-/

variable {M D k : ℕ} [NeZero M] {α : Type}

def window (L : Law α) (f : α → ZMod M) (k : ℕ) (a b : ZMod M) :=
  L.mean fun x => arc k (b+a*f x)

def deviation (L : Law α) (f : α → ZMod M) (D : ℕ) (a : ZMod M) :=
  (flat M).mean fun s => |window L f D a s - D/(M:ℝ)|

theorem window_mean (L : Law α) (f : α → ZMod M) (h : D ≤ M) (a : ZMod M) :
    (flat M).mean (window L f D a) = D/(M:ℝ) := by
  unfold window
  rw [Law.exchange]
  simp only [translate _ (arc D),arc_mean h,Law.const]

theorem arc_cover (k D : ℕ) (x b s : ZMod M) :
    arc k (b+x) * arc D (s+x) ≤
      arc (k+D) (b+(D:ZMod M)-s) * arc D (s+x) := by
  by_cases r : (s+x).val < D
  · apply mul_le_mul_of_nonneg_right _ (arc_ge ..)
    by_cases p : (b+x).val < k
    · have w : (b+(D:ZMod M)-s).val < k+D := by
        let t := (b+x).val+D-(s+x).val
        have v : (t:ZMod M) = b+(D:ZMod M)-s := by
          unfold t
          rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
          ring
        rw [← v,ZMod.val_natCast]
        exact (Nat.mod_le ..).trans_lt (by unfold t; omega)
      simp [arc,w,p]
    simpa [arc,p] using arc_ge (k+D) (b+(D:ZMod M)-s)
  simp [arc,r]

theorem smooth_upper (L : Law α) (f : α → ZMod M) (h : D ≤ M)
    (k : ℕ) (a b : ZMod M) :
    D/(M:ℝ) * window L f k a b ≤
      D/(M:ℝ) * ((k:ℝ)/M + D/(M:ℝ)) + deviation L f D a := by
  let cover := fun s : ZMod M => arc (k+D) (b+(D:ZMod M)-s)
  let r := D/(M:ℝ)
  have one (s : ZMod M) : L.mean (fun x => arc k (b+a*f x)*arc D (s+a*f x)) ≤
      r*cover s + |window L f D a s - r| := by
    apply (L.mono (g:=fun x => cover s * arc D (s+a*f x))
      (fun x _ => arc_cover k D (a*f x) b s)).trans
    rw [L.lmul]
    change cover s * window L f D a s ≤ _
    have l := mul_le_of_le_one_left (abs_nonneg (window L f D a s-r))
      (show cover s≤1 from arc_le ..)
    have v := mul_le_mul_of_nonneg_left (le_abs_self (window L f D a s-r))
      (show 0≤cover s from arc_ge ..)
    linarith
  have all := (flat M).mono (fun s _ => one s)
  simp only [Law.add,Law.lmul] at all
  rw [Law.exchange] at all
  simp only [Law.lmul,translate _ (arc D),arc_mean h,Law.rmul] at all
  have size : (flat M).mean cover ≤ (k:ℝ)/M + D/(M:ℝ) := by
    unfold cover
    rw [reflect _ (arc (k+D)),← add_div,← Nat.cast_add]
    exact arc_upper _
  rw [mul_comm _ (window ..)]
  exact all.trans (add_le_add (mul_le_mul_of_nonneg_left size
    (show 0≤r by unfold r; positivity)) (le_refl _))

theorem smooth (L : Law α) (f : α → ZMod M) (hd : 0<D) (h : D ≤ M)
    (hk : k ≤ M) (a b : ZMod M) :
    |window L f k a b - (k:ℝ)/M| ≤
      D/(M:ℝ) + (M:ℝ)/D * deviation L f D a := by
  have hM : 0<M := Nat.pos_of_ne_zero (NeZero.ne M)
  have pos : 0 < D/(M:ℝ) := by positivity
  have e : window L f k a b + window L f (M-k) a (b-(k:ZMod M)) = 1 := by
    unfold window
    rw [← L.add]
    apply Eq.trans _ (L.const 1)
    exact L.cong fun x _ => by rw [sub_add_eq_add_sub,arc_complement hk]
  have l (j : ℕ) (s : ZMod M) : window L f j a s ≤
      (j:ℝ)/M + D/(M:ℝ) + (M:ℝ)/D * deviation L f D a := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_add,← mul_assoc,div_mul_div_cancel₀ (by positivity : (M:ℝ) ≠ 0),
      div_self (by positivity : (D:ℝ)≠0),one_mul]
    exact smooth_upper L f h j a s
  have u := l (M-k) (b-(k:ZMod M))
  rw [Nat.cast_sub hk,sub_div,div_self (by positivity : (M:ℝ)≠0)] at u
  exact abs_le.mpr ⟨by linarith, by linarith [l k b]⟩

end

end CollatzAnalysis.Mixing
