import CollatzAnalysis.CircleSmooth

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# Testing a real cutoff by high source digits

On appending a suffix, the high digits undergo an affine permutation.
The low digits fill less than one more grid cell. Bracket an arbitrary
real cutoff between the adjacent grid edges, with strict comparison
also at integer endpoints.
-/

def source (w : Word) : ℝ := firstSource w / (2:ℝ)^w.length

def below (t r : ℝ) : ℝ := if r<t then 1 else 0

theorem source_mem (w : Word) : 0 ≤ source w ∧ source w < 1 := by
  unfold source
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast source_lt w)⟩

theorem below_mem (t r : ℝ) : 0 ≤ below t r ∧ below t r ≤ 1 := by
  unfold below
  split <;> norm_num

theorem below_mono {s t x : ℝ} (h : s ≤ t) : below s x ≤ below t x := by
  unfold below
  split_ifs <;> first | norm_num1; done | linarith

variable {M D : ℕ} [NeZero M] {α : Type}

theorem real_window (L : Law α) (f : α → ZMod M) (a b : ZMod M)
    (hd : 0 < D) (h : D ≤ M) (R : α → ℝ)
    (slot : ∀ v ∈ L.support, ((b+a*f v).val:ℝ) ≤ R v * M ∧
      R v * M < ((b+a*f v).val:ℝ)+1)
    {t : ℝ} (ht : 0 ≤ t) (tt : t ≤ 1) :
    |(L.mean fun v => below t (R v)) - t| ≤
      1/(M:ℝ) + (D/(M:ℝ) + (M:ℝ)/D * deviation L f D a) := by
  have hm : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have pm : (0:ℝ)<M := by exact_mod_cast hm
  let k := ⌊t*M⌋₊
  have k₀ : (k:ℝ) ≤ t*M := Nat.floor_le (by positivity)
  have k₁ : t*M < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have km : k ≤ M := by
    exact_mod_cast k₀.trans (mul_le_of_le_one_left pm.le tt)
  let l := min (k+1) M
  have l₁ : (l:ℝ) ≤ k+1 := by exact_mod_cast min_le_left (k+1) M
  have left : window L f k a b ≤ L.mean fun v => below t (R v) := by
    apply L.mono
    intro v hv
    have r := (slot v hv).2
    by_cases p : (b+a*f v).val < k
    · have u : ((b+a*f v).val:ℝ)+1 ≤ k := by exact_mod_cast p
      have q : R v < t := (mul_lt_mul_iff_left₀ pm).mp ((r.trans_le u).trans_le k₀)
      simp [below,arc,p,q]
    simpa [arc,p] using (below_mem t (R v)).1
  have right : (L.mean fun v => below t (R v)) ≤ window L f l a b := by
    apply L.mono
    intro v hv
    have r := (slot v hv).1
    by_cases p : R v < t
    · have u : ((b+a*f v).val:ℝ) < k+1 :=
        r.trans_lt ((mul_lt_mul_of_pos_right p pm).trans k₁)
      have q : (b+a*f v).val < l :=
        lt_min (by exact_mod_cast u) (ZMod.val_lt _)
      simp [below,arc,p,q]
    simpa [below,p] using arc_ge l (b+a*f v)
  have s := (abs_le.mp (smooth L f hd h km a b)).1
  have r := (abs_le.mp (smooth L f hd h (show l ≤ M from min_le_right ..) a b)).2
  have p : t ≤ (k:ℝ)/M+1/(M:ℝ) := by rw [← add_div]; exact (le_div_iff₀ pm).mpr k₁.le
  have q : (l:ℝ)/M ≤ t+1/(M:ℝ) := by
    rw [div_le_iff₀ pm,add_mul,div_mul_cancel₀ _ pm.ne']
    linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def input (M : ℕ) (v : Word) : ZMod M := firstSource v

omit [NeZero M] in
theorem source_slot {l : ℕ} (e : M = 2^l) (u v : Word) (hv : v.length = l)
    (a : ZMod M) (inv : a*3^ones u = 1) :
    let b := -(a*(residue u:ZMod M))
    ((b+a*input M v).val:ℝ) ≤ source (u++v) * M ∧
      source (u++v) * M < ((b+a*input M v).val:ℝ)+1 := by
  obtain ⟨j,r,h,t⟩ := source_join u v
  rw [hv,← e] at r t
  have p : (residue u:ZMod M)+3^ones u*(j:ZMod M) = input M v := by
    have i : ((residue u+3^ones u*j:ℕ):ZMod M) = firstSource v := by
      rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,t,Nat.mod_eq_of_lt (by
        rw [e,← hv]; exact source_lt _)]
    push_cast at i
    exact i
  have g : -(a*(residue u:ZMod M))+a*input M v = (j:ZMod M) := by
    rw [← p,mul_add,← mul_assoc,inv,one_mul,neg_add_cancel_left]
  have k : source (u++v)*M = source u+j := by
    rw [source,source,h,e,List.length_append,hv,pow_add]
    push_cast
    field_simp
  dsimp only
  rw [g,ZMod.val_natCast_of_lt r,k]
  constructor <;> linarith [(source_mem u).1,(source_mem u).2]

end

end CollatzAnalysis.Mixing
