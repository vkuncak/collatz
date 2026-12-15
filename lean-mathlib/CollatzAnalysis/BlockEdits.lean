import CollatzAnalysis.CutRank

/-!
# How many edits can one bad prefix create?

Compare the patterns of strict increases of two integer sequences.
A mismatch in a length-k block needs disagreement of the sequences
at one of two neighboring positions. Each position is charged at
most twice per offset. The weighted count in the next file allows
different blocks to have very different edit counts.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

def edits (A H : ℕ → ℤ) (i k : ℕ) :=
  (range k).filter fun r => rising A (i+r)≠rising H (i+r)

def wrongAt (A H : ℕ → ℤ) (i : ℕ) : ℕ := if A i≠H i then 1 else 0

def departures (A H : ℕ → ℤ) (s : ℕ) := ∑ i ∈ range s, wrongAt A H i

def startsAt (A H : ℕ → ℤ) (s k : ℕ) :=
  (range (s-k)).filter fun i => A i=H i

theorem starts_lower (A H : ℕ → ℤ) (s k : ℕ) :
    s ≤ k + departures A H s + (startsAt A H s k).card := by
  have a := card_filter_add_card_filter_not (s:=range (s-k)) fun i => A i=H i
  simp only [card_range,← ne_eq] at a
  have b : ((range (s-k)).filter fun i => A i≠H i).card ≤ departures A H s := by
    unfold departures wrongAt
    rw [sum_boole,Nat.cast_id]
    exact card_le_card (filter_subset_filter _ (range_mono (Nat.sub_le ..)))
  unfold startsAt
  omega

theorem add_shift_bound {s k r : ℕ} {I : Finset ℕ} (sub : I⊆range (s-k)) (le : r≤k)
    (f : ℕ → ℕ) : ∑ i ∈ I, f (i+r) ≤ ∑ j ∈ range s, f j := by
  have a : I.image (·+r)⊆range s := by
    intro _ g
    rcases mem_image.mp g with ⟨i,v,rfl⟩
    have := mem_range.mp (sub v)
    exact mem_range.mpr (by omega)
  have b : Set.InjOn (·+r) (I:Set ℕ) := by
    intro i _ j _ e
    exact Nat.add_right_cancel e
  rw [← sum_image (f:=f) b]
  exact sum_le_sum_of_subset_of_nonneg a (by intros; omega)

theorem charge_edit (A H : ℕ → ℤ) (i : ℕ) :
    (if rising A i≠rising H i then 1 else 0) ≤ wrongAt A H i+wrongAt A H (i+1) := by
  by_cases h : A i=H i
  · by_cases l : A (i+1)=H (i+1)
    · simp [rising,h,l]
    · simp [wrongAt,l]; split <;> omega
  · simp [wrongAt,h]; split <;> omega

theorem edit_budget {s k : ℕ} {I : Finset ℕ} (sub : I⊆range (s-k))
    (A H : ℕ → ℤ) :
    (∑ i ∈ I, (edits A H i k).card) ≤ 2*k*departures A H s := by
  have h (i : ℕ) : (edits A H i k).card =
      ∑ r ∈ range k, if rising A (i+r)≠rising H (i+r) then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  simp_rw [h]
  rw [sum_comm]
  calc
    _ ≤ ∑ r ∈ range k, (departures A H s + departures A H s) := by
      apply sum_le_sum
      intro r m
      have g := mem_range.mp m
      refine (sum_le_sum (s:=I) fun i _ => charge_edit A H (i+r)).trans ?_
      simp_rw [add_assoc _ r 1]
      rw [sum_add_distrib]
      exact Nat.add_le_add (add_shift_bound sub g.le _) (add_shift_bound sub g _)
    _ = _ := by simp [two_mul,add_mul,mul_add]

def DistinctAt (A : ℕ → ℤ) (I : Finset ℕ) (k : ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, (∀ r, r<k → rising A (i+r)=rising A (j+r)) → i=j

theorem edit_inj {A : ℕ → ℤ} {I : Finset ℕ} {k : ℕ} (d : DistinctAt A I k)
    (a b : ℝ) :
    Set.InjOn (fun i => (cutRank a b i k, edits A (staircase a b) i k)) (I:Set ℕ) := by
  intro i u j v eq
  obtain ⟨p,q⟩ := Prod.mk.inj eq
  apply d i u j v
  intro r m
  have g := rank_recovers p m
  have e := Iff.of_eq (congrArg (r ∈ ·) q)
  simp only [edits,mem_filter,mem_range,m,true_and,g] at e
  cases h : rising (staircase a b) (j+r) <;>
    cases x : rising A (i+r) <;> cases y : rising A (j+r) <;>
    simp_all

end CollatzAnalysis.Survival
