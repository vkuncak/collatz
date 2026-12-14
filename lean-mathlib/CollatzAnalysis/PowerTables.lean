import CollatzAnalysis.PowerSlots

/-!
# Bounds for distinct entries, including a partial binary period

Adding one more column can introduce fewer values than there are
occurrences. Bound that increase by a whole column with a rounded
start count. For the lower bound discard the partial period and use
the penultimate column. The two roundings cost only fixed factors
when the table contains a complete period.
-/

namespace CollatzAnalysis.Powers

open Collatz Collatz.FirstRows Collatz.ResidueProduct Table Finset
open scoped Classical

theorem mass_union (p : ℝ) (A B : Finset ℕ) :
    mass p (A ∪ B) ≤ mass p A + mass p B := by
  have h : 0≤mass p (A ∩ B) := sum_nonneg fun _ _ => by positivity
  exact (le_add_of_nonneg_right h).trans_eq sum_union_inter

theorem add_column {N d k : ℕ} {p : ℝ} (hp : 0≤p) (l : N≤d*2^(k+1)) :
    total p N (k+1) ≤ total p N k + scale p (d*2^(k+1)) * factor p ^ (k+1) := by
  have sub : destinations N (k+1) ⊆ destinations N k ∪ pack (k+1) d := by
    intro y e
    rw [destinations,List.mem_toFinset,all_seen] at e
    obtain ⟨x,i,h,a,rfl⟩ := e
    rw [mem_union]
    by_cases q : i≤k
    · left
      rw [destinations,List.mem_toFinset,all_seen]
      exact ⟨x,i,h,q,rfl⟩
    right
    rw [show i=k+1 by omega]
    exact pack_mem (h.trans_le l)
  exact ((mass_mono p sub).trans (mass_union ..)).trans (add_le_add le_rfl (pack_upper hp _ _))

theorem scale_mono {p : ℝ} (hp : 0≤p) {N M : ℕ} (l : N≤M) :
    scale p N ≤ scale p M := by
  have h : (N:ℝ)≤M := by exact_mod_cast l
  exact mul_le_mul h (Real.rpow_le_rpow (by positivity) h hp) (by positivity) (by positivity)

theorem column_bound {N i : ℕ} {p : ℝ} (hp : 0≤p) (l : 2^(i+1)≤N) :
    total p N (i+1) ≤ total p N i + scale p 2 * scale p N * factor p ^ (i+1) := by
  let q := 2^(i+1)
  let d := N/q+1
  change q≤N at l
  have h : N≤d*q := by
    show N≤(N/q+1)*q
    rw [Nat.succ_mul]
    exact (Nat.lt_div_mul_add (by dsimp [q]; positivity : 0<q)).le
  have r : d*q≤2*N := by
    have e := Nat.div_mul_le_self N q
    dsimp [d]
    rw [Nat.succ_mul]
    omega
  have u := scale_mono hp r
  rw [scale_mul p 2 N] at u
  exact (add_column hp h).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right u (pow_nonneg (positive p).le _)))

theorem left_out {N t : ℕ} {p : ℝ} (hp : 0≤p) (n : 2^t≤N) (i : ℕ) (h : i≤t) :
    total p N t - total p N i ≤
      scale p 2 * scale p N * ∑ j ∈ Ico (i+1) (t+1), factor p ^ j := by
  induction t,h using Nat.le_induction with
  | base => simp
  | succ t a ih =>
    have u := ih ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ t)).trans n)
    rw [sum_Ico_succ_top (by omega : i+1≤t+1),mul_add]
    linarith [column_bound hp n]

theorem at_start {p : ℝ} (hp : 0≤p) (N : ℕ) : total p N 0 ≤ scale p N := by
  have sub : destinations N 0 ⊆ range N := by
    intro y u
    rw [destinations,List.mem_toFinset,all_seen] at u
    obtain ⟨x,i,a,b,rfl⟩ := u
    simpa [show i=0 by omega,orbit] using a
  refine (mass_mono p sub).trans ?_
  have e : scale p N=∑ _j ∈ range N, (N:ℝ)^p := by simp [scale]
  rw [e]
  exact sum_le_sum fun j h => Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (mem_range.mp h).le) hp

theorem scale_two {p : ℝ} (hp : 0≤p) : 1 ≤ scale p 2 := by
  simpa [scale] using scale_mono hp (show 1≤2 by decide)

theorem upper {N t : ℕ} {p : ℝ} (hp : 0≤p) (n : 2^t≤N) :
    total p N t ≤ scale p 2 * scale p N * ∑ j ∈ range (t+1), factor p ^ j := by
  have x := left_out hp n 0 (Nat.zero_le t)
  have y := (at_start hp N).trans (le_mul_of_one_le_left
    (show 0≤scale p N by unfold scale; positivity) (scale_two hp))
  rw [← sum_range_add_sum_Ico (f:=fun j => factor p ^ j) (show 1≤t+1 by omega)]
  simp only [sum_range_one,pow_zero,mul_add,mul_one]
  linarith

theorem whole_lower {p : ℝ} (hp : 1≤p) (b i : ℕ) :
    scale p (b*2^(i+1)) * factor p ^ (i+1) ≤
      (5*(1+3^p))* total p (b*2^(i+1)) (i+1) := by
  rw [scale_step,pow_succ]
  have u := (picked_lower hp b i).trans (total_mono p le_rfl (Nat.le_succ i))
  have := mul_le_mul_of_nonneg_right u (by positivity : 0≤1+(3:ℝ)^p)
  linarith

theorem lower {N t : ℕ} {p : ℝ} (hp : 1≤p) (n : 2^t≤N) (ht : 0<t) :
    scale p N * factor p ^ t ≤
      scale p 2 * (5*(1+3^p))* total p N t := by
  let b := N/2^t
  have f : b*2^t≤N := Nat.div_mul_le_self ..
  have g : 2^t≤b*2^t := Nat.le_mul_of_pos_left _ ((Nat.le_div_iff_mul_le
    (by positivity : 0<2^t)).mpr (by simpa using n))
  have h : N≤2*(b*2^t) := by
    have : N < b*2^t+2^t := Nat.lt_div_mul_add (by positivity)
    omega
  have a := scale_mono (by linarith : 0≤p) h
  rw [scale_mul] at a
  refine (mul_le_mul_of_nonneg_right a (pow_nonneg (positive p).le _)).trans ?_
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
  cases t with
  | zero => omega
  | succ i =>
    exact (whole_lower hp b i).trans
      (mul_le_mul_of_nonneg_left (total_mono p f le_rfl) (by positivity))

end CollatzAnalysis.Powers
