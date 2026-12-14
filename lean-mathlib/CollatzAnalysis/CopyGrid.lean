import CollatzAnalysis.RatioAtoms
import CollatzAnalysis.CutScale
import Collatz.DueCopies

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# The exact grid for the first predicted date

Index the predicted discoveries by parity word and copy.
The inverse profile decides membership. The power of the
height furnishes the probability of the word and a power
on a grid shifted by the normalized least endpoint.
-/

def choices (N n : ℕ) :=
  (words n ×ˢ range N).filter (fun a => Selected N a.1 a.2)

def selectedValue (a : Word × ℕ) := copyHeight a.1 a.2

theorem due_image (N n : ℕ) : due N n=(choices N n).image selectedValue := by
  ext y
  simp only [mem_due,due_copies,mem_image,choices,mem_filter,mem_product,
    mem_words,mem_range,Prod.exists,selectedValue]
  exact ⟨fun ⟨w,l,j,t,a,e⟩ => ⟨w,j,⟨⟨l,t⟩,a⟩,e⟩,
    fun ⟨w,j,⟨⟨l,t⟩,a⟩,e⟩ => ⟨w,l,j,t,a,e⟩⟩

theorem choices_inj (N n : ℕ) : Set.InjOn selectedValue (choices N n) := by
  intro ⟨v,j⟩ a ⟨w,k⟩ b e
  simp only [mem_coe,choices,mem_filter,mem_product,mem_words] at a b
  obtain ⟨rfl,rfl⟩ := copy_unique (j:=j) (k:=k) (a.1.1.trans b.1.1.symm) a.2.1 b.2.1 e
  rfl

def piece (s b x : ℝ) := if b≤x ∧ x<1 then x^s else 0

def grid (N : ℕ) (R s b v : ℝ) :=
  (∑ j ∈ range N, piece s b ((v+j)/R))/R

variable {N n : ℕ} {w : Word}

theorem coordinate (N n : ℕ) (w : Word) (j : ℕ) :
    (Mixing.endpoint w+j)/spanPeriods N n =
      (copyHeight w j:ℝ)/3^ones w/spanPeriods N n := by
  rw [Mixing.endpoint,copyHeight]
  push_cast
  congr 1
  field_simp

theorem selected_iff (a : 0<N) (l : w.length=n) (j : ℕ) :
    Selected N w j ↔ barrier w≤(Mixing.endpoint w+j)/spanPeriods N n ∧
      (Mixing.endpoint w+j)/spanPeriods N n<1 := by
  by_cases h : Live w
  · rw [Selected,l,and_iff_right h,coordinate,barrier,ite_eq_left h]
    have b := periods_pos a n
    rw [le_div_iff₀ b,div_lt_iff₀ b,one_mul,spanPeriods]
    field_simp
    norm_cast
    simp only [mul_comm]
  rw [barrier,ite_eq_right h]
  exact iff_of_false (fun q => h q.1) (fun q => q.2.not_ge q.1)

theorem copy_power (a : 0<N) (n : ℕ) (s : ℝ) (w : Word) (j : ℕ) :
    (copyHeight w j:ℝ)^s/layerScale s N n =
      (draw (odds_positive s) n).mass w *
      (((Mixing.endpoint w+j)/spanPeriods N n)^s/spanPeriods N n) := by
  have e : ((3:ℝ)^ones w)^s=powerOdds s^ones w := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
    rfl
  have b := periods_pos a n
  rw [coordinate,Real.div_rpow (by positivity) b.le,Real.div_rpow (by positivity)
      (by positivity),e,layerScale]
  have := odds_positive s
  have := powerScale_pos s n
  change _ = powerOdds s^ones w / powerScale s n * _
  field_simp

theorem grid_identity (a : 0<N) (n : ℕ) (s : ℝ) :
    Powers.mass s (due N n)/layerScale s N n =
      (draw (odds_positive s) n).mean
        (fun w => grid N (spanPeriods N n) s (barrier w) (Mixing.endpoint w)) := by
  rw [Powers.mass,due_image,sum_image (choices_inj ..),choices,sum_filter,sum_product,sum_div,Law.mean]
  apply sum_congr rfl
  intro w hw
  have l := mem_words.mp hw
  simp only [grid,sum_div,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [piece,selectedValue,← selected_iff a l j]
  by_cases d : Selected N w j
  · simp only [d,ite_true,copy_power a n s w]
  simp [d]

end

end CollatzAnalysis.Survival
