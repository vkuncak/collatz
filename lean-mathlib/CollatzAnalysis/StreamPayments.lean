import CollatzAnalysis.StreamQuotaStep
import CollatzAnalysis.AlignedCount

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# An inequality with the dates and rises still visible

Recover an ordinary winning start from its height at
date $d$. We only need this inverse on its image.
Charge each ordinary start in the enlarged period to
a winning replacement, recording the two differences
in time and rise count. The index set covers all choices
even though we round the time bound up to $8j/5$.
-/

def recover (d y : ℕ) := if h : ∃ x, ¬Loss x d ∧ walk d x=y then h.choose else 0

theorem recovers {d x : ℕ} (p : ¬Loss x d) : recover d (walk d x)=x := by
  have h : ∃ u, ¬Loss u d ∧ walk d u=walk d x := ⟨x,p,rfl⟩
  rw [recover,dite_eq_left h]
  exact one_per_height h.choose_spec.1 p h.choose_spec.2

abbrev Item := Σ _ : ℕ, Σ _ : ℕ, ℕ

def capacity (j : ℕ) := 8*j/5

def bills (d r : ℕ) : Finset Item :=
  (range (r+1)).sigma fun j =>
    (range (capacity j+1)).sigma fun i => cells (d+i) (r-j)

def readBack (d : ℕ) (u : Item) := recover d (walk (d+u.2.1) u.2.2)

def due (z : ℝ) (i j : ℕ) := (1+z)^i / (3*z)^j

def fee (z : ℝ) (d r : ℕ) (u : Item) :=
  due z u.2.1 u.1 * coin z (d+u.2.1) (r-u.1) u.2.2

def base (d r : ℕ) := (range (stride d r)).filter fun x => ¬Loss x d

variable {z : ℝ} {d r x : ℕ}

theorem base_sum (z : ℝ) (d r : ℕ) :
    ∑ x ∈ base d r, coin z d r x=wins z d := by
  induction r with
  | zero =>
    rw [← quota_zero z d,quota]
    simp only [base,cells,zero_budget]
  | succ r ih =>
    rw [base,sum_filter,three_parts,sum_range_add,sum_range_add,
      ← sum_add_distrib,← sum_add_distrib,← ih,base,sum_filter]
    apply sum_congr rfl
    intro x _
    rw [Nat.add_comm (stride d r+_),← Nat.add_assoc,Nat.add_comm (stride d r) x,
      stride,loss_shift,loss_shift,loss_shift]
    by_cases h : ¬Loss x d
    · simp only [ite_eq_left h]
      exact ternary_sum z d r x
    simp only [ite_eq_right h,add_zero]

theorem pay (p : 0<z) {i j v : ℕ} (h : Link d r x i j v) :
    coin z d r x=due z i j * coin z (d+i) (r-j) v := by
  have u : (3:ℝ)^r=3^j*3^(r-j) := by rw [← pow_add,Nat.add_sub_of_le h.2.1]
  rw [coin,due,coin,h.2.2.2.1,pow_add,pow_add,u,mul_pow]
  field_simp

theorem accounted (p : 0<z) (x : ℕ) (b : x∈base d r) :
    ∃ u ∈ bills d r, readBack d u=x ∧ coin z d r x≤fee z d r u := by
  simp only [base,mem_filter,mem_range] at b
  obtain ⟨i,j,v,h⟩ := link b.1 b.2
  have paid := pay p h
  obtain ⟨l,a,e,_,g,k⟩ := h
  refine ⟨⟨j,i,v⟩,?_,?_,paid.le⟩
  · simp only [bills,mem_sigma,mem_range,mem_cells,capacity]
    have := five_eight l
    exact ⟨by omega,by omega,g,k⟩
  change recover d (walk (d+i) v)=x
  rw [e,recovers b.2]

theorem ledger (p : 0<z) (d r : ℕ) :
    wins z d ≤ ∑ j ∈ range (r+1), ∑ i ∈ range (capacity j+1),
      due z i j * quota z (d+i) (r-j) := by
  have g (u : Item) : 0≤fee z d r u := by unfold fee due coin;positivity
  have a := cover_sum (base d r) (bills d r) (readBack d) (coin z d r) (fee z d r) g (accounted p)
  rw [base_sum,bills,sum_sigma] at a
  simpa only [sum_sigma,fee,quota,mul_sum] using a

end

end CollatzAnalysis.Extra
