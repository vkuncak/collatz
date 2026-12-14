import CollatzAnalysis.UniformSquare
import CollatzAnalysis.NeighborLimit

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# Squared heights among rows already matched by a fixed time

Freeze the set of rows that have a balanced meeting by time k.
Within each class the normalized endpoint has second moment
tending to 1/3. The slope factor gives that class its biased
word probability. Keep k fixed throughout this calculation.
-/

open Coordinated

theorem nine : (0:ℝ)<9 := by norm_num

theorem row_data {n : ℕ} {w : Word} (h : w.length=n) :
    oddCount n (firstSource w) = ones w ∧
      Collatz.walk n (firstSource w) = residue w := by
  subst n
  exact ⟨(word_count ((word_iff ..).mp (source_path w).matches)).trans (count_rises w),
    (source_path w).orbit_eq⟩

theorem row_exists {n x : ℕ} (l : x<2^n) :
    ∃ w ∈ words n, firstSource w=x := by
  obtain ⟨w,h,p⟩ := path_word x n
  exact ⟨w,mem_words.mpr h,by rw [p.source,h,Nat.mod_eq_of_lt l]⟩

theorem period_total (n : ℕ) (f : ℕ → ℝ) :
    ∑ w ∈ words n, f (firstSource w) = ∑ x ∈ range (2^n), f x := by
  apply sum_bij (fun w _ => firstSource w)
  · intro w hw
    rw [← mem_words.mp hw]
    exact mem_range.mpr (source_lt _)
  · exact fun _ h _ g e => source_inj ((mem_words.mp h).trans (mem_words.mp g).symm) e
  · intro x hx
    obtain ⟨w,a,b⟩ := row_exists (mem_range.mp hx)
    exact ⟨w,a,b⟩
  · exact fun _ _ => rfl

theorem weight_row {n : ℕ} {w : Word} (h : w.length=n) :
    weight n (firstSource w) = (draw nine n).mass w := by
  rw [weight,Neighbors.square,(row_data h).1]
  simp [draw,show (1:ℝ)+9=10 by norm_num]

theorem square_row {n : ℕ} {w : Word} (h : w.length=n) :
    (Collatz.walk n (firstSource w):ℝ)^2/10^n =
      (draw nine n).mass w * Mixing.endpoint w ^ 2 := by
  rw [← weight_row h,weight,square_scale,scale,(row_data h).1,(row_data h).2,Mixing.endpoint]
  push_cast
  field_simp

def columnSquare (n x : ℕ) := (Collatz.walk n x:ℝ)^2/10^n

def frozen (d k n : ℕ) := ∑ x ∈ range (2^n), if Met d k x then columnSquare n x else 0

def mark (d k : ℕ) (w : Word) : ℝ := if Met d k (firstSource w) then 1 else 0

theorem mark_prefix {k : ℕ} {u : Word} (h : u.length=k) (d : ℕ) (v : Word) :
    mark d k (u++v) = mark d k u := by
  have l := (source_path (u++v)).split
  obtain ⟨_,q,_⟩ := l
  have e := q.source
  rw [h] at e
  simp only [mark,e,← met_mod]

theorem lower_mean (d k : ℕ) : lower d k = (draw nine k).mean (mark d k) := by
  rw [lower,← period_total,Law.mean]
  apply sum_congr rfl
  intro w hw
  simp only [bank,mark,weight_row (mem_words.mp hw),mul_ite,mul_one,mul_zero]

theorem frozen_mean (d k n : ℕ) : frozen d k n =
    (draw nine n).mean fun w => mark d k w * Mixing.endpoint w ^ 2 := by
  rw [frozen,← period_total,Law.mean]
  apply sum_congr rfl
  intro w hw
  simp only [columnSquare,square_row (mem_words.mp hw),mark,
    ite_mul,one_mul,zero_mul,mul_ite,mul_zero]

theorem frozen_limit (d k : ℕ) : Tendsto (frozen d k) atTop (𝓝 (lower d k * (1/3:ℝ))) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  rw [lower_mean,← Law.rmul]
  simp only [frozen_mean,add_comm _ k,draw_split nine k]
  apply Law.tendsto
  intro u hu
  simp only [mark_prefix (mem_words.mp hu),Law.lmul]
  exact (endpoint_square nine u).const_mul _

end

end CollatzAnalysis.Pairs
