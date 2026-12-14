import CollatzAnalysis.DepthExcess
import CollatzAnalysis.ProgressionSum
import Collatz.RootPath

/-!
# A union of ternary progressions

Attach a nonnegative cutoff $B_w$ to each word. At $y$ retain
only the largest cutoff from a word admitting $y$. This gives
one contribution per destination regardless of ties.

Insert the words in order of increasing numbers of rises.
When we insert $w$, its class modulo $3^h$ is finer than
every earlier class. The previous maximum is therefore
constant on this entire class. This lets us pay for one
interval of one progression at each insertion.
-/

namespace CollatzAnalysis.Table

open Collatz.ResidueProduct Visits Tilt Finset
open scoped Classical

noncomputable def cap (W : Finset Word) (B : Word → ℝ) (y : ℕ) : ℝ :=
  W.fold max 0 (fun w => if Root w y then B w else 0)

variable {W : Finset Word} {B : Word → ℝ} {y : ℕ} {w : Word}

theorem cap_nonneg (W : Finset Word) (B : Word → ℝ) (y : ℕ) : 0 ≤ cap W B y := by
  rw [cap,le_fold_max];exact Or.inl le_rfl

theorem le_cap (a : w ∈ W) (r : Root w y) : B w ≤ cap W B y := by
  rw [cap,le_fold_max];exact Or.inr ⟨w,a,by rw [ite_eq_left r]⟩

theorem lt_cap {b : ℝ} (h : 0≤b) : b < cap W B y ↔
    ∃ w ∈ W, Root w y ∧ b < B w := by
  rw [cap,lt_fold_max, or_iff_right (not_lt.mpr h)]
  exact exists_congr fun v => and_congr_right fun _ => by
    split <;> grind

def Finest (w : Word) (W : Finset Word) := ∀ v ∈ W, ones v ≤ ones w

theorem cap_same (e : Finest w W) (r : Root w y) : cap W B y = cap W B (residue w) := by
  apply fold_congr
  intro v h
  have a := (root_iff w _).1 r
  have d := Nat.pow_dvd_pow 3 (e v h)
  have l : y%3^ones v = residue w%3^ones v := by
    rw [← a,Nat.mod_mod_of_dvd _ d]
  simp_rw [root_iff,l]

theorem cap_insert (e : Finest w W) (B : Word → ℝ) (y : ℕ) :
    cap (insert w W) B y =
      if Root w y then max (B w) (cap W B (residue w)) else cap W B y := by
  unfold cap
  rw [fold_insert_idem]
  by_cases r : Root w y
  · rw [ite_eq_left r,ite_eq_left r]
    exact congrArg (max (B w)) (cap_same e r)
  simp only [r,ite_false]
  exact max_eq_right (cap_nonneg _ _ _)

noncomputable def total (f : ℝ → ℝ) (L : ℕ) (W : Finset Word) (B : Word → ℝ) :=
  ∑ y ∈ range L, tick f (cap W B y) y

theorem total_step (e : Finest w W) (f : ℝ → ℝ) (L : ℕ) (B : Word → ℝ) :
    total f L (insert w W) B - total f L W B =
    grid f L (3^ones w) (residue w) (max (B w) (cap W B (residue w))) -
    grid f L (3^ones w) (residue w) (cap W B (residue w)) := by
  simp only [total,grid,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [cap_insert e]
  by_cases q : Root w i
  · rw [ite_eq_left q,cap_same e q]
    simp [(root_iff w _).1 q]
  simp [q,mt (root_iff w _).2 q]

noncomputable def model (F : ℝ → ℝ) (t : ℕ) (W : Finset Word) (B : Word → ℝ) :=
  average t (fun i => F (cap W B i))

theorem model_step (e : Finest w W) (F : ℝ → ℝ) {t : ℕ} (l : ones w ≤ t) (B : Word → ℝ) :
    model F t (insert w W) B - model F t W B =
    (F (max (B w) (cap W B (residue w))) - F (cap W B (residue w)))/3^ones w := by
  unfold model
  rw [← average_sub]
  have k (i : ℕ) : F (cap (insert w W) B i) - F (cap W B i) =
      (F (max (B w) (cap W B (residue w))) - F (cap W B (residue w))) * flag w i := by
    rw [cap_insert e,flag]
    by_cases h : Root w i
    · rw [ite_eq_left h,ite_eq_left h,cap_same e h,mul_one]
    rw [ite_eq_right h,ite_eq_right h,sub_self,mul_zero]
  simp_rw [k]
  rw [average_scale,flag_average l,mul_one_div]

variable {f F : ℝ → ℝ}

theorem Test.approx (h : Test f F) (W : Finset Word) {t L : ℕ}
    (l : ∀ w ∈ W, ones w ≤ t) (b : ∀ w ∈ W, 0 ≤ B w ∧ B w < L) :
    |total f L W B - model F t W B| ≤ 4 * ∑ w ∈ W, f (B w) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with e | e
    · have n (j : ℕ) : ¬(j:ℝ)<0 := by simp
      simp [e,total,model,cap,tick,n,h.start,average_const]
    obtain ⟨w,hw,top⟩ := exists_max_image W ones e
    let V := W.erase w
    have sub : V ⊆ W := erase_subset w W
    have best : Finest w V := fun v hv => top v (sub hv)
    have prev := ih V (erase_ssubset hw) (fun v hv => l v (sub hv)) (fun v hv => b v (sub hv))
    have step := h.change (residue_lt w) (cap_nonneg V B (residue w)) (b w hw).1 (b w hw).2
    push_cast at step
    have d : |(total f L (insert w V) B-total f L V B) -
        (model F t (insert w V) B - model F t V B)| ≤ 4*f (B w) := by
      rw [total_step best,model_step best _ (l w hw)]
      exact step
    rw [show W = insert w V from (insert_erase hw).symm, sum_insert (show w∉V by simp [V])]
    rw [abs_le] at d prev ⊢
    constructor <;> linarith

/-!
## Moving each cutoff by at most one spacing

The exact affine formula includes a translation. Ignore it
first, then compare the resulting maxima. Any change at a
destination is paid for by one word attaining the larger
maximum. A word moves the cutoff by at most its spacing
$3^h$, and has weight $1/3^h$ among destinations.
-/

theorem cap_mono {A : Word → ℝ} (h : ∀ w ∈ W, A w ≤ B w) (i : ℕ) :
    cap W A i ≤ cap W B i := by
  rw [cap,fold_max_le]
  refine ⟨cap_nonneg ..,?_⟩
  intro w hw
  split
  · exact (h w hw).trans (le_cap hw ‹Root w i›)
  exact cap_nonneg ..

theorem Test.moved (h : Test f F) {A : Word → ℝ}
    (r : ∀ w ∈ W, 0 ≤ A w ∧ A w ≤ B w ∧ B w ≤ A w + 3^ones w) (i : ℕ) :
    F (cap W B i) - F (cap W A i) ≤
      ∑ w ∈ W, (3^ones w*f (B w)) * flag w i := by
  have pos (v : Word) (hv : v∈W) : 0 ≤ 3^ones v * f (B v) * flag v i := by
    have l := h.pos ((r v hv).1.trans (r v hv).2.1)
    unfold flag; split <;> positivity
  by_cases eq : cap W B i ≤ cap W A i
  · exact (sub_nonpos.mpr (h.increasing (cap_nonneg ..) eq)).trans (sum_nonneg pos)
  have hp := (cap_nonneg W A i).trans_lt (lt_of_not_ge eq)
  have hle : cap W B i ≤ cap W B i := le_rfl
  rw [cap, le_fold_max] at hle
  rcases hle with e|⟨w,u,b⟩
  · exact (hp.not_ge e).elim
  have c : Root w i := by
    by_contra z
    rw [ite_eq_right z] at b
    exact hp.not_ge b
  rw [ite_eq_left c] at b
  have pe : cap W B i = B w := le_antisymm b (le_cap u c)
  apply le_trans _ (single_le_sum pos u)
  rw [pe,flag,ite_eq_left c,mul_one]
  apply (sub_le_sub_left (h.increasing (r w u).1 (le_cap u c)) _).trans
  apply (h.high (r w u).1 (r w u).2.1).trans
  exact mul_le_mul_of_nonneg_right (by linarith [(r w u).2.2])
    (h.pos ((r w u).1.trans (r w u).2.1))

theorem average_sum {α : Type} (t : ℕ) (W : Finset α) (g : α → ℕ → ℝ) :
    average t (fun i => ∑ w ∈ W, g w i) = ∑ w ∈ W, average t (g w) := by
  simp only [average,← sum_div];rw [sum_comm]

theorem Test.correction (h : Test f F) {A : Word → ℝ} {t : ℕ}
    (l : ∀ w ∈ W, ones w ≤ t)
    (r : ∀ w ∈ W, 0 ≤ A w ∧ A w ≤ B w ∧ B w ≤ A w + 3^ones w) :
    |model F t W B - model F t W A| ≤ ∑ w ∈ W, f (B w) := by
  have low : model F t W A ≤ model F t W B :=
    average_le (fun i => h.increasing (cap_nonneg ..) (cap_mono (fun w v => (r w v).2.1) i))
  rw [abs_of_nonneg (sub_nonneg.mpr low),model,model,← average_sub]
  apply (average_le (h.moved r)).trans_eq
  rw [average_sum t W (fun w i => 3^ones w * f (B w) * flag w i)]
  apply sum_congr rfl
  intro w hw
  rw [average_scale,flag_average (l w hw)]
  field_simp

theorem Test.compare (h : Test f F) {A : Word → ℝ} {t L : ℕ}
    (l : ∀ w ∈ W, ones w ≤ t) (b : ∀ w ∈ W, B w < L)
    (r : ∀ w ∈ W, 0 ≤ A w ∧ A w ≤ B w ∧ B w ≤ A w + 3^ones w) :
    |total f L W B - model F t W A| ≤ 5 * ∑ w ∈ W, f (B w) := by
  have a := h.approx W l (fun w v => ⟨(r w v).1.trans (r w v).2.1,b w v⟩)
  have d := h.correction l r
  rw [abs_le] at a d ⊢
  constructor <;> linarith

end CollatzAnalysis.Table
