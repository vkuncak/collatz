import CollatzAnalysis.StreamSoloLimit
import Collatz.StreamCreditRate

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# Mass on one binary and ternary period

A cell at $(d,r)$ is a representative in $[0,2^d3^r)$.
We choose the chronological parities with odds $z$
and the high ternary digits uniformly. At $r=0$ we
recover the ordinary winning mass from Chapter 19.
-/

def cells (d r : ℕ) := (range (stride d r)).filter fun x => ¬byRises d r x

def coin (z : ℝ) (d r x : ℕ) := z^oddCount d x / ((1+z)^d * 3^r)

def quota (z : ℝ) (d r : ℕ) := ∑ x ∈ cells d r, coin z d r x

variable {z : ℝ} {d r x : ℕ}

theorem mem_cells : x∈cells d r ↔ x<stride d r ∧ ¬byRises d r x := by
  simp [cells]

theorem coin_pos (p : 0<z) (d r x : ℕ) : 0<coin z d r x := by unfold coin; positivity

theorem quota_nonneg (p : 0<z) (d r : ℕ) : 0≤quota z d r :=
  sum_nonneg fun _ _ => (coin_pos p ..).le

theorem quota_zero (z : ℝ) (d : ℕ) : quota z d 0=wins z d := by
  symm
  unfold wins Survival.mass quota
  apply sum_bij (fun w _ => firstSource w)
  · intro w hw
    obtain ⟨l,p⟩ := mem_pool.mp hw
    rw [mem_cells,zero_budget,← l]
    exact ⟨by simpa [stride] using source_lt w,p⟩
  · intro w hw v hv eq
    exact source_inj ((mem_pool.mp hw).1.trans (mem_pool.mp hv).1.symm) eq
  · intro x hx
    rw [mem_cells,zero_budget] at hx
    obtain ⟨w,l,e⟩ := path_word x d
    have a : firstSource w=x := by
      rw [e.source,l,Nat.mod_eq_of_lt (by simpa [stride] using hx.1)]
    exact ⟨w,mem_pool.mpr ⟨l,by rw [Live,a,l];exact hx.2⟩,a⟩
  intro w hw
  rw [wt,coin,← (mem_pool.mp hw).1,path_count (source_path w),pow_zero,mul_one]

def entry (z : ℝ) (d r x : ℕ) :=
  if ¬byRises d r x then coin z d r x else 0

theorem quota_sum (z : ℝ) (d r : ℕ) :
    quota z d r=∑ x ∈ range (stride d r), entry z d r x := by
  rw [quota,cells,sum_filter]
  rfl

end

end CollatzAnalysis.Extra
