import CollatzAnalysis.SourceUniform

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# The least endpoint has the same uniform limit

In units of their respective periods the least source and
the least endpoint are close whenever the word has many
rises. The expected error is exponentially small, even if an
arbitrary prefix is fixed in advance.
-/

variable {z : ℝ}

def endpoint (w : Word) : ℝ := residue w / (3:ℝ)^ones w

def slack (w : Word) : ℝ := (1/2:ℝ)^ones w

theorem endpoint_mem (w : Word) : 0≤endpoint w ∧ endpoint w < 1 := by
  unfold endpoint
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast residue_lt w)⟩

theorem shift_bound (w : Word) : shift w ≤ slack w * 3^ones w := by
  have b : (2:ℝ)^ones w * (C w + (2:ℝ)^w.length) ≤ 3^ones w * (2:ℝ)^w.length :=
    by exact_mod_cast shift_ceiling w
  rw [shift,slack,div_pow,one_pow]
  field_simp
  nlinarith [show 0<(2:ℝ)^ones w*2^w.length by positivity]

theorem endpoint_eq (w : Word) : endpoint w = source w + shift w / 3^ones w := by
  have l : (2:ℝ)^w.length*residue w = 3^ones w * firstSource w + C w := by
    exact_mod_cast (show 2^w.length*residue w = 3^ones w*firstSource w + C w from source_path w)
  unfold endpoint source shift
  field_simp
  linarith

theorem endpoint_gap (w : Word) : source w ≤ endpoint w ∧ endpoint w ≤ source w + slack w := by
  rw [endpoint_eq]
  exact ⟨le_add_of_nonneg_right (div_nonneg (shift_small w).1 (by positivity)),
    add_le_add (le_refl _) ((div_le_iff₀ (by positivity)).mpr (shift_bound w))⟩

theorem slack_mem (w : Word) : 0 < slack w ∧ slack w ≤ 1 :=
  ⟨by unfold slack; positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem slack_suffix (u v : Word) : slack (u++v) ≤ slack v := by
  rw [slack,ones_append,pow_add]
  exact mul_le_of_le_one_left (slack_mem v).1.le (slack_mem u).2

theorem slack_mean (hz : 0<z) (n : ℕ) :
    (draw hz n).mean slack = ((1+z/2)/(1+z))^n := by
  rw [draw_formula,div_pow]
  simp only [slack,← mul_pow,mul_one_div,Powers.all_words]

theorem slack_limit (hz : 0<z) : Tendsto (fun n => (draw hz n).mean slack) atTop (𝓝 0) := by
  simp only [slack_mean]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith))

theorem below_antitone {x y : ℝ} (h : x ≤ y) (t : ℝ) : below t y ≤ below t x := by
  unfold below
  split_ifs <;> first | norm_num1; done | linarith

theorem below_slack {δ t x y r : ℝ} (hd : 0<δ) (hr : 0≤r) (e : y≤x+r) :
    below (t-δ) x ≤ below t y + r/δ := by
  have p : 0≤r/δ := by positivity
  by_cases h : r<δ
  · apply le_add_of_le_of_nonneg _ p
    unfold below
    split_ifs <;> first | norm_num1; done | linarith
  exact (below_mem ..).2.trans (le_add_of_nonneg_of_le (below_mem ..).1
    ((one_le_div hd).mpr (by linarith)))

theorem endpoint_uniform (hz : 0<z) : Uniform hz endpoint := by
  intro ε he
  let δ := ε/3
  have hd : 0<δ := by unfold δ; positivity
  have e := (slack_limit hz).div_const δ
  rw [zero_div] at e
  filter_upwards [(source_uniform hz).all source_mem hd,e.eventually (gt_mem_nhds hd)]
    with n hn hs w t ht tt
  have right : cdf hz endpoint n w t ≤ cdf hz source n w t :=
    Law.mono _ fun u _ => below_antitone (endpoint_gap _).1 _
  have left : cdf hz source n w (t-δ) ≤ cdf hz endpoint n w t + (draw hz n).mean slack/δ := by
    rw [← Law.div,cdf,cdf,← Law.add]
    exact Law.mono _ fun u _ => below_slack hd (slack_mem u).1.le
      ((endpoint_gap _).2.trans (add_le_add (le_refl _) (slack_suffix w u)))
  have s := (abs_lt.mp (hn w t)).2
  rw [clip_eq ht tt] at s
  have q := (abs_lt.mp (hn w (t-δ))).1
  have k : t-δ ≤ clip (t-δ) := le_min (by linarith) (le_max_right ..)
  change (draw hz n).mean slack/δ < δ at hs
  have a : ε = 3*δ := by unfold δ; ring
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end

end CollatzAnalysis.Mixing
