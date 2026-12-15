import CollatzAnalysis.GapBelow
import Collatz.ExceptionSize

/-!
# From a possible exception to the mass of its class

The core proof in `Collatz.ExceptionSize` restricts possible
exceptions at $h$ odd steps and $e$ falls to the growing list
of length parameter $e+2$. The theorem `power_below` supplies
the needed inequality unconditionally.

Count each such $x$ with weight $2^{-(h+e)}$. We include
all shortcut endpoints, even or odd. The comparison with
the odd-map cylinders of manuscripts 152 and 167 is explained
in the report. Lean proves the bounds on this larger sum.

The contribution from $e$ after multiplying by $2^h$ is at
most $4/2^{\lfloor e/20\rfloor}$. We keep the exact tail
of this geometric sum as `remainingWeight`. For large $h$
the early terms vanish by `LiftException.horizon`.
-/

namespace CollatzAnalysis.Survival

open Collatz Multiplier BandRecord
open scoped Classical

variable {x h e : ℕ}

theorem odd_falls (p : ¬Loss x h) (l : 4*2^WordGrowth.falls h x≤x) :
    OddPrefixes x h :=
  odd_all_falls power_below p l

noncomputable def exceptions (h e : ℕ) := (Finset.range (2^(h+e))).filter (LiftException h e)

theorem mem_exceptions : x ∈ exceptions h e ↔ LiftException h e x := by
  simp only [exceptions,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun p => ⟨p.range,p⟩⟩

theorem exceptions_count (a : 2≤h) (e : ℕ) :
    2^(e/20)*(exceptions h e).card ≤ 2^(e+2) := by
  have s : exceptions h e ⊆ (active (e+2)).toFinset := fun x m =>
    List.mem_toFinset.mpr ((mem_exceptions.mp m).listed power_below a)
  exact (Nat.mul_le_mul_left _ ((Finset.card_le_card s).trans (List.toFinset_card_le _))).trans
    (small_list _)

noncomputable def exceptionalWeight (h e : ℕ) : ℝ := (exceptions h e).card / (2:ℝ)^(h+e)

noncomputable def exceptionalMass (h : ℕ) : ℝ := ∑ e ∈ Finset.range h, exceptionalWeight h e

theorem exceptionalWeight_le (a : 2≤h) (e : ℕ) :
    2^h*exceptionalWeight h e ≤ 4/(2:ℝ)^(e/20) := by
  have c : (2:ℝ)^(e/20)*(exceptions h e).card ≤ 2^(e+2) := by
    exact_mod_cast exceptions_count a e
  rw [exceptionalWeight,pow_add,← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (2:ℝ)^h≠0),
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((2:ℝ)^(e/20))]
  rw [pow_add] at c
  linarith only [c]

noncomputable def remainingWeight (e : ℕ) : ℝ := (160-4*((e%20:ℕ):ℝ))/(2:ℝ)^(e/20)

theorem remaining_nonneg (e : ℕ) : 0≤remainingWeight e := by
  have l : ((e%20:ℕ):ℝ)<20 := by exact_mod_cast Nat.mod_lt e (by decide : 0<20)
  exact div_nonneg (by linarith) (by positivity)

theorem remaining_step (e : ℕ) :
    remainingWeight e=4/(2:ℝ)^(e/20)+remainingWeight (e+1) := by
  unfold remainingWeight
  by_cases q : e%20=19
  · rw [q, show (e+1)/20=e/20+1 by omega, show (e+1)%20=0 by omega,pow_succ]
    push_cast
    ring
  rw [show (e+1)/20=e/20 by omega, show (e+1)%20=e%20+1 by omega]
  push_cast
  ring

theorem exceptions_vanish {d : ℕ} (k : exceptionHorizon d≤h) (l : e≤d) :
    exceptionalWeight h e=0 := by
  have f : exceptions h e = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x u
    have := (mem_exceptions.mp u).horizon power_below
    have := exceptionHorizon_mono l
    omega
  simp [exceptionalWeight,f]

theorem mass_remainder (a : 2≤h) (d : ℕ)
    (s : ∀ e<d, exceptionalWeight h e=0) (n : ℕ) :
    2^h*(∑ e ∈ Finset.range n, exceptionalWeight h e)+remainingWeight (max d n)
      ≤ remainingWeight d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge n d with l|l
    · rw [s _ l,add_zero,max_eq_left l]
      rw [max_eq_left l.le] at ih
      exact ih
    rw [max_eq_right l,remaining_step] at ih
    rw [max_eq_right (Nat.le_succ_of_le l),mul_add]
    linarith only [ih,exceptionalWeight_le a n]

theorem mass_after (a : 2≤h) (d : ℕ) (s : ∀ e<d, exceptionalWeight h e=0) :
    2^h*exceptionalMass h ≤ remainingWeight d :=
  (le_add_of_nonneg_right (remaining_nonneg (max d h))).trans (mass_remainder a d s h)

theorem mass_bound (a : 2≤h) : exceptionalMass h ≤ 160/(2:ℝ)^h := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa [remainingWeight] using mass_after a 0 (fun _ q => by omega)

theorem mass_decay {j : ℕ} (a : 8*2^(40*j)≤h) :
    2^h*exceptionalMass h ≤ 160/(2:ℝ)^j := by
  have v := Nat.two_pow_pos (40*j)
  have k : exceptionHorizon (20*j)≤h :=
    (exceptionHorizon_size _).trans (by rwa [show 2*(20*j)=40*j by omega])
  have z := mass_after (show 2≤h by omega) (20*j) (fun _ q => exceptions_vanish k q.le)
  simpa [remainingWeight, Nat.mul_div_cancel_left] using z

open Filter Topology

theorem exceptional_nonneg (h : ℕ) : 0≤exceptionalMass h :=
  Finset.sum_nonneg fun _ _ => by unfold exceptionalWeight; positivity

theorem mass_little :
    Tendsto (fun h : ℕ => 2^h * exceptionalMass h) atTop (𝓝 0) := by
  have l := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).const_div_atTop (160:ℝ)
  refine Metric.tendsto_nhds.mpr (fun ε p => ?_)
  obtain ⟨j,b⟩ := (l.eventually (gt_mem_nhds p)).exists
  filter_upwards [eventually_ge_atTop (8*2^(40*j))] with h a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by positivity) (exceptional_nonneg h))]
  exact lt_of_le_of_lt (mass_decay a) b

end CollatzAnalysis.Survival
