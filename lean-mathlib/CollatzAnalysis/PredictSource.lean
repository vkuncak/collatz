import CollatzAnalysis.SourceWindow
import CollatzAnalysis.OddMultiplier
import CollatzAnalysis.RiseRate

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# What can the first letters predict?

Fix an arbitrary initial word. Reveal n fresh biased letters.
Now choose *any* cutoff using the revealed letters. Hide the
last l biased letters. Averaged over the n revealed letters, even
the absolute prediction error for the source tends to zero with
suitable block lengths. This bound also permits choosing a different
cutoff for every revealed word.
-/

variable {M P D : ℕ} [NeZero M] {z : ℝ}

def largest (z : ℝ) := max 1 z/(1+z)

theorem largest_mem (hz : 0<z) : 0 < largest z ∧ largest z < 1 := by
  unfold largest
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (max_lt (by linarith) (by linarith))⟩

theorem atom_le (hz : 0<z) (l : ℕ) (w : Word) (hw : w ∈ (draw hz l).support) :
    (draw hz l).mass w ≤ largest z ^ l := by
  have e : w.length = l := mem_words.mp hw
  have b : ones w ≤ l := e ▸ (show ones w ≤ w.length from List.count_le_length ..)
  unfold largest
  rw [div_pow]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ hz.le (le_max_right 1 z) _).trans
      (pow_le_pow_right₀ (le_max_left ..) b)) (by positivity)

theorem deviation_cap (hz : 0<z) (l : ℕ) (le : D ≤ M) (a : ZMod M) :
    |deviation (draw hz l) (input M) D a| ≤ 1 := by
  have pos : (0:ℝ)<M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have p : 0 ≤ D/(M:ℝ) := by positivity
  have q : D/(M:ℝ) ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast le)
  apply (Law.abs_le ..).trans
  apply Law.le
  intro s _
  rw [abs_abs]
  have i : 0 ≤ window (draw hz l) (input M) D a s := Law.ge _ fun _ _ => arc_ge ..
  have j : window (draw hz l) (input M) D a s ≤ 1 := Law.le _ fun _ _ => arc_le ..
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mean_deviation (hz : 0<z) {l m K : ℕ} (hm : m ≤ l)
    (hl : M = 2^l) (hd : D = 2^m) (e : M = K*D)
    (hp : 0<P) (ord : orderOf (3:ZMod M) = P) (size : M=4*P)
    (j n : ℕ) :
    ((draw hz n).mean fun u =>
      deviation (draw hz l) (input M) D (back M P (j+ones u))) ≤
      2*√(largest z ^ l) + walkError z P n := by
  let f := deviation (draw hz l) (input M) D
  have bound (y : Word) (hy : y ∈ (draw hz l).support) : firstSource y < M := by
    rw [hl,← mem_words.mp hy]
    exact source_lt _
  have inj : Set.InjOn firstSource (draw hz l).support := by
    intro v hv w hw eq
    exact source_inj ((mem_words.mp hv).trans (mem_words.mp hw).symm) eq
  have a : ((∑ i ∈ range P, f (back M P i))/(P:ℝ))^2 ≤ 4 * largest z ^ l :=
    (subgroup_square hp ord size f).trans (mul_le_mul_of_nonneg_left
      (deviation_bound (draw hz l) firstSource hm hl hd e bound inj
        (pow_nonneg (largest_mem hz).1.le l) (atom_le hz l)) (by norm_num))
  have u := Real.sqrt_le_sqrt a
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (by norm_num),show √(4:ℝ) = 2 by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num] at u
  have le : D≤M := by rw [hl,hd]; exact Nat.pow_le_pow_right (by decide) hm
  have r := walk_bound hz hp (g:=fun i => f (back M P i))
    (fun i => congrArg f (back_period M P i)) (fun i => deviation_cap hz l le _) n j
  change walk hz (fun i => f (back M P i)) n j ≤ _
  linarith [(abs_le.mp u).2,(abs_le.mp r).2]

def guessError (hz : 0<z) (w : Word) (l : ℕ) (t : Word → ℝ) (u : Word) :=
  |((draw hz l).mean fun v => below (t u) (source (w++u++v))) - t u|

theorem predict (hz : 0<z) {l m K : ℕ} (hm : m ≤ l)
    (hl : M = 2^l) (hd : D = 2^m) (e : M = K*D)
    (hp : 0<P) (ord : orderOf (3:ZMod M) = P) (size : M=4*P)
    (w : Word) (n : ℕ) (t : Word → ℝ) (ht : ∀ u, 0≤t u ∧ t u≤1) :
    (draw hz n).mean (guessError hz w l t) ≤ 1/(M:ℝ) +
      (D/(M:ℝ) + (M:ℝ)/D * (2*√(largest z ^ l) + walkError z P n)) := by
  have pos : 0<D := by rw [hd]; positivity
  have le : D≤M := by rw [hl,hd]; exact Nat.pow_le_pow_right (by decide) hm
  let A := fun u => back M P (ones w+ones u)
  have step (u : Word) : guessError hz w l t u ≤ 1/(M:ℝ) +
      (D/(M:ℝ) + (M:ℝ)/D * deviation (draw hz l) (input M) D (A u)) := by
    have inv : A u * 3^ones (w++u) = (1:ZMod M) := by
      rw [ones_append]
      exact inverse hp ord _
    exact real_window (draw hz l) (input M) (A u) _ pos le
      (fun v => source (w++u++v)) (fun v hv =>
        source_slot hl (w++u) v (mem_words.mp hv) (A u) inv) (ht u).1 (ht u).2
  apply ((draw hz n).mono (fun u _ => step u)).trans
  rw [Law.add,Law.const,Law.add,Law.const,Law.lmul]
  exact add_le_add (le_refl _) (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (mean_deviation hz hm hl hd e hp ord size (ones w) n)
    (by positivity)))

theorem predict_binary (hz : 0<z) (w : Word) (r m n : ℕ)
    (t : Word → ℝ) (ht : ∀ u, 0≤t u ∧ t u≤1) :
    (draw hz n).mean (guessError hz w (r+m+3) t) ≤
      2/(2:ℝ)^r + (2:ℝ)^r * (2*√(largest z ^ (r+m+3)) + walkError z (2^(r+m+1)) n) := by
  have e : (2:ℕ)^(r+m+3) = 2^r*2^(m+3:ℕ) := by rw [add_assoc,pow_add]
  have a : (2:ℕ)^(r+m+3) = 4*2^(r+m+1:ℕ) := by rw [pow_succ _ (r+m+2),pow_succ _ (r+m+1)]; ring
  apply (predict hz (m:=m+3) (l:=r+m+3) (D:=2^(m+3)) (by omega) rfl rfl e
    (by positivity) (exact_order (r+m)) a w n t ht).trans
  have le : 1/(2^(r+m+3):ℝ) ≤ 1/(2:ℝ)^r := by gcongr <;> first | omega | norm_num
  push_cast
  have i : (2:ℝ)^(r+m+3) = 2^r*2^(m+3) := by rw [add_assoc,pow_add]
  rw [i] at le ⊢
  rw [mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^(m+3)≠0)]
  have p : (2:ℝ)^(m+3)/(2^r*2^(m+3)) = 1/(2:ℝ)^r := by field_simp
  rw [p,show (2:ℝ)/2^r= 1/2^r+1/2^r by ring,add_assoc (1/(2:ℝ)^r) (1/2^r)]
  exact add_le_add le (le_refl _)

end

end CollatzAnalysis.Mixing
