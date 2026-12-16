import CollatzAnalysis.StreamWeightedCount
import CollatzAnalysis.StreamCreditExact

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# Actual starts in a full period

Use any matched $c,r$ and any $A>0$. At date $d$
count starts in $[AP,(A+1)P)$, where $P=2^d3^r$,
having no smaller positive visitor by time $d+c$.
The equality below also identifies their biased mass
using the same rule on the parities of the actual starts.
-/

def survivors (d c r A : ℕ) :=
  (Ico (A*stride d r) ((A+1)*stride d r)).filter fun x => ¬Meeting d c x

variable {d c r A x : ℕ} {z a : ℝ}

theorem in_period (l : Matched c r) (p : 0<A) (b : x<stride d r) :
    x+stride d r*A ∈ survivors d c r A ↔ x∈cells d r := by
  rw [survivors,mem_filter,mem_Ico,mem_cells,CollatzAnalysis.Credit.exact_meeting l _ _ p,
      clocks l,Nat.add_mul,one_mul,Nat.mul_comm A]
  exact and_congr (by omega) Iff.rfl

theorem period_image (l : Matched c r) (p : 0<A) (d : ℕ) :
    survivors d c r A=(cells d r).image (fun x => x+stride d r*A) := by
  ext x
  rw [mem_image]
  constructor
  · intro h
    have k := h
    rw [survivors,mem_filter,mem_Ico,Nat.add_mul,one_mul,Nat.mul_comm A] at k
    obtain ⟨v,e⟩ := Nat.exists_eq_add_of_le k.1.1
    rw [Nat.add_comm] at e
    exact ⟨v,(in_period l p (by omega)).mp (e ▸ h),e.symm⟩
  rintro ⟨v,h,rfl⟩
  exact (in_period l p (mem_cells.mp h).1).mpr h

theorem period_card (l : Matched c r) (p : 0<A) (d : ℕ) :
    (survivors d c r A).card=(cells d r).card := by
  rw [period_image l p]
  exact card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)

theorem period_mass (l : Matched c r) (p : 0<A) (z : ℝ) (d : ℕ) :
    measured z d r (survivors d c r A)=quota z d r := by
  rw [measured,period_image l p,sum_image (fun _ _ _ _ e => Nat.add_right_cancel e)]
  apply sum_congr rfl
  intro x _
  rw [coin,coin,stride,Nat.mul_assoc,(walk_lift d ..).2]

theorem real_share (l : Matched c r) (p : 0<A) (d : ℕ) :
    (3/200)*wins 2 d≤measured 2 d r (survivors d c r A) := by
  rw [period_mass l p]
  exact explicit_share ..

theorem real_rate (h : a<wordEntropy) :
    ∀ᶠ n : ℕ in atTop, ∀ c r A : ℕ, Matched c r → 0<A →
      exp a^n≤((survivors n c r A).card:ℝ)/3^r ∧
      ((survivors n c r A).card:ℝ)/3^r≤exp wordEntropy^n := by
  filter_upwards [uniform_rate h] with n g
  intro c r A m p
  rw [period_card m p]
  exact g r

end

end CollatzAnalysis.Extra
