import CollatzAnalysis.PowerTables
import Collatz.CornerRule

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# A uniform finite error at arbitrary cutoffs

Compare the discrete predictions with the discrete table,
both cumulatively and at one date. In either case all mistakes
come from the same small rectangle of visits. The power bound
also uses the sharp time envelope.
-/

def actual (N n : ℕ) := (FirstRows.layer T N n).toFinset
def predicted (N n : ℕ) := (destinations N n).filter (Predicted N n)
def due (N n : ℕ) := (destinations N n).filter (Due N n)

def edge (N n : ℕ) :=
  ((Ico (N-n/3) N) ×ˢ range (n+1)).image (fun a => Collatz.walk a.2 a.1)

variable {N n y : ℕ}

theorem mem_predicted : y ∈ predicted N n ↔ Predicted N n y :=
  mem_filter.trans (and_iff_right_of_imp fun h => List.mem_toFinset.mpr (predicted_sound h))

theorem mem_due : y ∈ due N n ↔ Due N n y :=
  mem_filter.trans (and_iff_right_of_imp fun h => List.mem_toFinset.mpr (predicted_sound h.1))

theorem mem_actual : y ∈ actual N n ↔ y ∈ FirstRows.layer T N n :=
  List.mem_toFinset

theorem mem_edge : y ∈ edge N n ↔ Edge N n y := by
  simp only [edge,mem_image,Prod.exists,mem_product,mem_Ico,mem_range,Nat.lt_succ_iff,Edge]
  exact ⟨fun ⟨v,i,⟨⟨a,b⟩,c⟩,e⟩ => ⟨v,i,a,b,c,e⟩,
    fun ⟨v,i,a,b,c,e⟩ => ⟨v,i,⟨⟨a,b⟩,c⟩,e⟩⟩

theorem edge_count (N n : ℕ) : (edge N n).card ≤ (n/3)*(n+1) := by
  refine card_image_le.trans ?_
  rw [card_product,card_range,Nat.card_Ico]
  exact Nat.mul_le_mul_right _ (by omega)

def AgreeOff (E A B : Finset ℕ) := ∀ y, y ∉ E → (y ∈ A ↔ y ∈ B)

theorem cumulative_outside (N n : ℕ) :
    AgreeOff (edge N n) (destinations N n) (predicted N n) := by
  intro y e
  rw [mem_predicted,destinations,List.mem_toFinset]
  exact ⟨fun h => Classical.byContradiction fun a => e (mem_edge.mpr (missed_edge h a)),predicted_sound⟩

theorem date_outside (N n : ℕ) : AgreeOff (edge N n) (actual N n) (due N n) := by
  intro y e
  rw [mem_actual,mem_due,iff_comm]
  exact Classical.byContradiction fun a => e (mem_edge.mpr (due_disagrees a))

theorem edge_below (a : y ∈ edge N n) : (y:ℝ)≤N*(3/2:ℝ)^n := by
  obtain ⟨x,i,_,b,c,rfl⟩ := mem_edge.mp a
  have h : (2:ℝ)^i*((Collatz.walk i x:ℝ)+1)≤3^i*((x:ℝ)+1) := by
    exact_mod_cast PeakTail.envelope x i
  have u : (x:ℝ)+1≤N := by exact_mod_cast b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) c)
    (by positivity : (0:ℝ)≤N))
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (N:ℝ)]
  linarith [mul_le_mul_of_nonneg_left u (show (0:ℝ)≤3^i by positivity),
    show (0:ℝ)≤2^i by positivity]

def mismatches (A B : Finset ℕ) := (A \ B) ∪ (B \ A)

theorem AgreeOff.bound {E A B : Finset ℕ} (h : AgreeOff E A B) :
    mismatches A B ⊆ E := by
  intro x a
  by_contra b
  simp [mismatches,h x b] at a

theorem prediction_count (N n : ℕ) :
    (mismatches (destinations N n) (predicted N n)).card ≤ (n/3)*(n+1) ∧
    (mismatches (actual N n) (due N n)).card ≤ (n/3)*(n+1) := by
  exact ⟨(card_le_card (cumulative_outside N n).bound).trans (edge_count N n),
    (card_le_card (date_outside N n).bound).trans (edge_count N n)⟩

theorem AgreeOff.mass {E A B : Finset ℕ} (h : AgreeOff E A B) (s : ℝ) :
    |Powers.mass s A-Powers.mass s B| ≤ Powers.mass s E := by
  have a : A ⊆ B ∪ E := by
    intro x u
    by_cases b : x ∈ E
    · exact mem_union_right _ b
    exact mem_union_left _ ((h x b).mp u)
  have b : B ⊆ A ∪ E := by
    intro x u
    by_cases b : x ∈ E
    · exact mem_union_right _ b
    exact mem_union_left _ ((h x b).mpr u)
  have p := (Powers.mass_mono s a).trans (Powers.mass_union ..)
  have q := (Powers.mass_mono s b).trans (Powers.mass_union ..)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def edgeBound (s : ℝ) (N n : ℕ) := (((n/3)*(n+1):ℕ):ℝ)*((N:ℝ)*(3/2:ℝ)^n)^s

theorem edge_power {s : ℝ} (hs : 0≤s) (N n : ℕ) :
    Powers.mass s (edge N n) ≤ edgeBound s N n := by
  calc
    _ ≤ ∑ _y ∈ edge N n, ((N:ℝ)*(3/2:ℝ)^n)^s :=
      sum_le_sum fun _ h => Real.rpow_le_rpow (by positivity) (edge_below h) hs
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (edge_count N n)) (by positivity)

theorem prediction_error {s : ℝ} (hs : 0≤s) (N n : ℕ) :
    |Powers.total s N n-Powers.mass s (predicted N n)|≤edgeBound s N n ∧
    |Powers.mass s (actual N n)-Powers.mass s (due N n)|≤edgeBound s N n :=
  ⟨((cumulative_outside N n).mass s).trans (edge_power hs N n),
   ((date_outside N n).mass s).trans (edge_power hs N n)⟩

/-- Restore every missing height by running only the boundary rows. -/
theorem restore (N n : ℕ) :
    destinations N n = predicted N n ∪ edge N n := by
  ext y
  rw [mem_union,mem_predicted,mem_edge,destinations,List.mem_toFinset]
  constructor
  · intro h
    by_cases a : Predicted N n y
    · exact .inl a
    exact .inr (missed_edge h a)
  rintro (a|⟨x,i,_,l,h,e⟩)
  · exact predicted_sound a
  exact FirstRows.all_seen.mpr ⟨x,i,l,h,e⟩

end

end CollatzAnalysis.Survival
