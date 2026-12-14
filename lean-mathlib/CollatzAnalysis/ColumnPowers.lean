import CollatzAnalysis.UnitPowers
import CollatzAnalysis.LiveHeights

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing Pairs

/-!
# From parity words to powers of actual heights

The table contains one row for each $0\le x<2^n$ at exactly
$n$ steps. Sum $Y^s$ over its final heights $Y$. In the full
table count each row. In the winning set count each distinct
height once. After division by $(1+3^s)^n$ the two sums are
expectations of the normalized endpoint to power $s$, with
odds $3^s$ and the appropriate winning test.
-/

def powerOdds (s : ℝ) := (3:ℝ)^s
def powerScale (s : ℝ) (n : ℕ) := (1+powerOdds s)^n
def fullColumn (s : ℝ) (n : ℕ) :=
  ∑ x ∈ range (2^n), (Collatz.walk n x:ℝ)^s
def wonColumn (s : ℝ) (n : ℕ) := ∑ y ∈ winningValues n, (y:ℝ)^s
def columnShare (s : ℝ) (n : ℕ) := wonColumn s n / fullColumn s n

theorem odds_positive (s : ℝ) : 0<powerOdds s := by unfold powerOdds;positivity

theorem powerScale_pos (s : ℝ) (n : ℕ) : 0<powerScale s n := by
  have := odds_positive s
  unfold powerScale;positivity

theorem power_row (s : ℝ) {n : ℕ} {w : Word} (l : w.length=n) :
    (Collatz.walk n (firstSource w):ℝ)^s/powerScale s n =
      (draw (odds_positive s) n).mass w * Mixing.endpoint w ^ s := by
  rw [(row_data l).2,Mixing.endpoint]
  have e : ((3:ℝ)^ones w)^s=powerOdds s^ones w := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
    rfl
  rw [Real.div_rpow (by positivity) (by positivity),e]
  change _ = powerOdds s^ones w / powerScale s n * _
  have := odds_positive s
  have := powerScale_pos s n
  field_simp

theorem full_normalized (s : ℝ) (n : ℕ) :
    fullColumn s n / powerScale s n =
      (draw (odds_positive s) n).mean (fun w => Mixing.endpoint w ^ s) := by
  rw [fullColumn,sum_div,← period_total]
  exact sum_congr rfl (fun w h => power_row s (mem_words.mp h))

theorem won_normalized (s : ℝ) (n : ℕ) :
    wonColumn s n / powerScale s n =
      observed (odds_positive s) Live (fun w => Mixing.endpoint w ^ s) n := by
  rw [wonColumn,winningValues,sum_image (winning_injective n),winningRows,sum_filter,sum_div,
    ← period_total]
  apply sum_congr rfl
  intro w hw
  have l := mem_words.mp hw
  change ((if ¬rejected (firstSource w) n then (Collatz.walk n (firstSource w):ℝ)^s
    else 0)/powerScale s n) = (draw (odds_positive s) n).mass w *
      (flag Live w * Mixing.endpoint w ^ s)
  have q : (¬rejected (firstSource w) n) ↔ Live w := by rw [rejected_iff_loss,Live,l]
  by_cases e : Live w
  · rw [ite_eq_left (q.mpr e),power_row s l,flag,ite_eq_left e,one_mul]
  rw [ite_eq_right (mt q.mp e),zero_div,flag,ite_eq_right e,zero_mul,mul_zero]

variable {s : ℝ}

theorem full_moment (hs : 0<s) :
    Tendsto (fun n => fullColumn s n / powerScale s n) atTop (𝓝 (1/(1+s))) := by
  simp_rw [full_normalized]
  exact full_power (odds_positive s) (endpoint_uniform _) endpoint_mem hs

theorem won_moment (hs : 0<s) :
    Tendsto (fun n => wonColumn s n / powerScale s n)
      atTop (𝓝 (share (powerOdds s) Live * (1/(1+s)))) := by
  simp_rw [won_normalized]
  have h (u : Word) :
      Tendsto (fun n => (draw (odds_positive s) n).mean
        fun w => Mixing.endpoint (u++w) ^ s) atTop (𝓝 (1/(1+s))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [uniform_power (odds_positive s) (endpoint_uniform _) endpoint_mem
      (half_pos he)] with n g
    rw [Real.dist_eq]
    exact (g u s hs).trans_lt (half_lt_self he)
  exact prefix_limit _ live_closed (fun w => ⟨rpow_nonneg (endpoint_mem w).1 s,
    rpow_le_one (endpoint_mem w).1 (endpoint_mem w).2.le hs.le⟩) h

theorem column_limit (hs : 0<s) :
    Tendsto (columnShare s) atTop (𝓝 (share (powerOdds s) Live)) := by
  have b : (1:ℝ)/(1+s)≠0 := by positivity
  have a := (won_moment hs).div (full_moment hs) b
  rw [mul_div_cancel_right₀ _ b] at a
  apply a.congr
  intro n
  rw [Pi.div_apply,div_div_div_cancel_right₀ (powerScale_pos s n).ne']
  rfl

theorem share_ratio (hs : 0<s) (d : 0≤drift (powerOdds s)) :
    Tendsto (fun n => columnShare s n / wins (powerOdds s) n) atTop (𝓝 1) := by
  have hz := odds_positive s
  have b : (1:ℝ)/(1+s)≠0 := by positivity
  have g := conditional_power hz live_closed (live_slow hz d) (endpoint_uniform _) endpoint_mem hs
  have a := g.div (full_moment hs) b
  rw [div_self b] at a
  apply a.congr
  intro n
  rw [Pi.div_apply,conditional,← won_normalized]
  change wonColumn s n / powerScale s n / wins (powerOdds s) n /
    (fullColumn s n / powerScale s n) = _
  rw [div_right_comm,div_div_div_cancel_right₀ (powerScale_pos s n).ne']
  rfl

theorem critical_column (hs : 0<s) (d : drift (powerOdds s)=0) :
    Tendsto (fun n => columnShare s n * √(n:ℝ)) atTop (𝓝 (rootConstant (powerOdds s))) := by
  have hz := odds_positive s
  have b := critical_exact hz d
  have t := (share_ratio hs d.ge).mul b
  rw [one_mul] at t
  apply t.congr'
  filter_upwards [b.eventually (lt_mem_nhds (rootConstant_pos hz d))] with n hn
  have p := pos_of_mul_pos_left hn (sqrt_nonneg _)
  rw [← mul_assoc,div_mul_cancel₀ _ p.ne']

end

end CollatzAnalysis.Survival
