import CollatzAnalysis.CopyGrid

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Mixing

/-!
# A shifted grid has just one uncertain point per cut

Let $0\le v<1$. The number of $v+j$ below a nonnegative
real $t$ is its integer part plus one if $v$ lies below
the fractional part. Allowing only $0\le j<N$ does not
change this formula for $t\le N$. A bound on the discrepancy
of the law of $v$ thus controls all cuts at once.
-/

def pointCount (N : ℕ) (t v : ℝ) := ∑ j ∈ range N, below t (v+j)

variable {N : ℕ} {v t b R s ε : ℝ}

theorem shifted_count (g : 0≤v ∧ v<1) (h : 0≤t) (a : t≤N) :
    pointCount N t v=⌊t⌋₊+below (t-⌊t⌋₊) v := by
  let m := ⌊t⌋₊
  have l : (m:ℝ)≤t := Nat.floor_le h
  have u : t<(m:ℝ)+1 := Nat.lt_floor_add_one _
  have p : m≤N := by exact_mod_cast l.trans a
  have e : pointCount m t v=m := by
    have r (j : ℕ) (hj : j ∈ range m) : below t (v+j)=1 := by
      have q : (j:ℝ)+1≤m := by exact_mod_cast mem_range.mp hj
      rw [below,ite_eq_left (by linarith [g.2])]
    unfold pointCount
    rw [sum_congr rfl r]
    simp
  change _=(m:ℝ)+below (t-m) v
  rcases p.eq_or_lt with y|p
  · rw [← y] at a ⊢
    rw [e,below,ite_eq_right (by linarith [g.1]),add_zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt p)
  have f (j : ℕ) (_ : j ∈ range k) : below t (v+((m+1+j:ℕ):ℝ))=0 := by
    push_cast
    rw [below,ite_eq_right (by linarith [g.1,show (0:ℝ)≤j by positivity])]
  unfold pointCount at *
  rw [sum_range_add,sum_congr rfl f,sum_const_zero,add_zero,sum_range_succ,e]
  simp [below,lt_sub_iff_add_lt]

variable {α : Type} (L : Law α) {V : α → ℝ}

theorem mean_count (g : ∀ i, 0≤V i ∧ V i<1)
    (e : ∀ u ∈ Set.Icc (0:ℝ) 1, |L.mean (fun i => below u (V i))-u|≤ε)
    (h : 0≤t) (a : t≤N) :
    |L.mean (fun i => pointCount N t (V i))-t|≤ε := by
  simp_rw [shifted_count (g _) h a,Law.add,Law.const]
  rw [add_comm,← sub_sub_eq_add_sub]
  exact e _ ⟨sub_nonneg.mpr (Nat.floor_le h),by linarith [Nat.lt_floor_add_one t]⟩

theorem count_le (g : 0≤v ∧ v<1) (h : 0≤t) (a : t≤N) :
    pointCount N t v≤t+1 := by
  rw [shifted_count g h a]
  exact add_le_add (Nat.floor_le h) (below_mem ..).2

theorem mean_band (g : ∀ i, 0≤V i ∧ V i<1)
    (e : ∀ u ∈ Set.Icc (0:ℝ) 1, |L.mean (fun i => below u (V i))-u|≤ε)
    (p : 0<R) (a : R≤N) (q : b ∈ Set.Icc (0:ℝ) 1) :
    |L.mean (fun i => (pointCount N R (V i)-pointCount N (b*R) (V i))/R)
      -(1-b)|≤2*ε/R := by
  have x := mean_count L g e p.le a
  have y := mean_count L g e (mul_nonneg q.1 p.le)
    ((mul_le_of_le_one_left p.le q.2).trans a)
  rw [Law.div,Law.sub,div_sub' p.ne',abs_div,abs_of_pos p]
  apply div_le_div_of_nonneg_right _ p.le
  exact abs_le.mpr ⟨by linarith [(abs_le.mp x).1,(abs_le.mp y).2],
    by linarith [(abs_le.mp x).2,(abs_le.mp y).1]⟩

theorem piece_bounds (g : 0≤v) (hs : 0≤s) (p : 0<R) (b : ℝ) :
    0≤piece s b (v/R) ∧ piece s b (v/R)≤below R v := by
  have f := div_nonneg g p.le
  unfold piece below
  simp only [div_lt_one p]
  split_ifs with a h
  · exact ⟨rpow_nonneg f _,rpow_le_one f ((div_lt_one p).mpr h).le hs⟩
  · exact (h a.2).elim
  all_goals norm_num

theorem grid_mem (g : 0≤v ∧ v<1) (hs : 0≤s) (p : 0<R) (a : R≤N) (b : ℝ) :
    0≤grid N R s b v ∧ grid N R s b v≤1+1/R := by
  unfold grid
  have h (j : ℕ) := piece_bounds (add_nonneg g.1 (Nat.cast_nonneg j)) hs p b
  refine ⟨div_nonneg (sum_nonneg fun j _ => (h j).1) p.le,?_⟩
  have f := (sum_le_sum (s:=range N) (fun j _ => (h j).2)).trans (count_le g p.le a)
  apply (div_le_iff₀ p).mpr
  rwa [add_mul,one_mul,div_mul_cancel₀ _ p.ne']

end

end CollatzAnalysis.Survival
