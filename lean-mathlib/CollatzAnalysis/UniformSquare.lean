import CollatzAnalysis.EndpointUniform

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# A square test for the uniform law

Bracket x² by the square of the next grid edge and that
quantity minus 2/m. Use only the probabilities of strict
cutoffs on the grid. This avoids assumptions about densities
or the probability assigned to any single grid point.
-/

theorem odd_sum (n : ℕ) : ∑ j ∈ range n, (2*(j:ℝ)+1) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

theorem square_sum (n : ℕ) :
    ∑ j ∈ range n, (2*(j:ℝ)+1)*(n-(j:ℝ)) = n*(n+1:ℝ)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have h (j : ℕ) : (2*(j:ℝ)+1)*(n+1-(j:ℝ)) =
        (2*(j:ℝ)+1)*(n-(j:ℝ)) + (2*(j:ℝ)+1) := by ring
    simp only [h]
    rw [sum_add_distrib,ih,odd_sum]
    ring

def nextEdge (n : ℕ) (x : ℝ) := ∑ j ∈ range n,
  (2*(j:ℝ)+1)*(1-below (j/(n:ℝ)) x)/(n:ℝ)^2

theorem edge_gap {n : ℕ} (hn : 0<n) {x : ℝ} (h : 0≤x ∧ x<1) :
    x^2 ≤ nextEdge n x ∧ nextEdge n x ≤ x^2 + 2/(n:ℝ) := by
  let i := ⌊x*n⌋₊
  have y : 0≤x*n := by exact mul_nonneg h.1 (by positivity)
  have p : (0:ℝ)<n := by positivity
  have q : i+1≤n := (Nat.floor_lt y).mpr ((mul_lt_of_lt_one_left p h.2))
  have s : nextEdge n x = ((i+1:ℝ)/n)^2 := by
    have f (j : ℕ) : (2*(j:ℝ)+1)*(1-below (j/(n:ℝ)) x) =
        if j < i+1 then 2*(j:ℝ)+1 else 0 := by
      have u : j < i+1 ↔ j/(n:ℝ) ≤ x := by
        rw [Nat.lt_succ_iff,Nat.le_floor_iff y,div_le_iff₀ p]
      simp only [below,u]
      split_ifs <;> first | ring1 | linarith
    have a : (range n).filter (fun j => j < i+1) = range (i+1) := by
      ext j; simp only [mem_filter,mem_range]; omega
    rw [nextEdge,← sum_div]
    simp only [f,← sum_filter,a,odd_sum,Nat.cast_add,Nat.cast_one,div_pow]
  have w : x ≤ (i+1:ℝ)/n := (le_div_iff₀ p).mpr (Nat.lt_floor_add_one _).le
  have z : (i+1:ℝ)/n ≤ 1 := (div_le_one p).mpr (by exact_mod_cast q)
  have r : (i+1:ℝ)/n ≤ x+1/(n:ℝ) := by
    rw [div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
    exact add_le_add (Nat.floor_le y) (le_refl _)
  rw [s]
  exact ⟨pow_le_pow_left₀ h.1 w _,by
    rw [show (2:ℝ)/n=2*(1/n) by ring]
    nlinarith [mul_le_mul_of_nonneg_left (show (i+1:ℝ)/n+x≤2 by linarith [h.2])
      (sub_nonneg.mpr w)]⟩

def edgeMean (m : ℕ) := ((m:ℝ)+1)*(2*m+1)/(6*(m:ℝ)^2)

theorem edge_value {m : ℕ} (h : 0<m) :
    ∑ j ∈ range m, (2*(j:ℝ)+1)*(1-(j:ℝ)/m)/(m:ℝ)^2 = edgeMean m := by
  have e (j : ℕ) : (2*(j:ℝ)+1)*(1-(j:ℝ)/m)/(m:ℝ)^2 =
      (2*(j:ℝ)+1)*(m-(j:ℝ))/(m:ℝ)^3 := by field_simp
  simp only [e,← sum_div,square_sum,edgeMean]
  field_simp

theorem edge_bounds {m : ℕ} (h : 0<m) :
    1/3 ≤ edgeMean m ∧ edgeMean m ≤ 1/3 + 1/(m:ℝ) := by
  have u : (1:ℝ)≤m := by exact_mod_cast h
  unfold edgeMean
  constructor <;> field_simp <;> nlinarith

variable {z : ℝ} {hz : 0<z} {X : Word → ℝ}

theorem Uniform.edge {m : ℕ} (h : Uniform hz X) (hm : 0<m) (w : Word)
    (fine : ∀ a, 0≤X a ∧ X a < 1) :
    Tendsto (fun n => (draw hz n).mean fun u => nextEdge m (X (w++u))) atTop
      (𝓝 (edgeMean m)) := by
  simp only [nextEdge,Law.sum,Law.div,Law.lmul,Law.sub,Law.const]
  rw [← edge_value hm]
  apply tendsto_finsetSum
  intro j hj
  have a : j/(m:ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast (mem_range.mp hj).le)
  have v := h.limit fine w (j/(m:ℝ))
  rw [clip_eq (by positivity) a] at v
  exact ((v.const_sub 1).const_mul _).div_const _

theorem Uniform.second (h : Uniform hz X) (w : Word)
    (fine : ∀ a, 0≤X a ∧ X a < 1) :
    Tendsto (fun n => (draw hz n).mean fun u => X (w++u)^2) atTop (𝓝 (1/3:ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨m,hm,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).eventually
      (gt_mem_nhds (by positivity : 0<ε/4)))).exists
  change 1/(m:ℝ) < ε/4 at hs
  filter_upwards [Metric.tendsto_nhds.mp (h.edge hm w fine) (ε/4) (by positivity)] with n hn
  have e := (draw hz n).mono (fun u _ => (edge_gap hm (fine (w++u))).1)
  have v := (draw hz n).mono (fun u _ => (edge_gap hm (fine (w++u))).2)
  rw [Law.add,Law.const] at v
  rw [Real.dist_eq] at hn ⊢
  rw [show (2:ℝ)/m=2*(1/m) by ring] at v
  obtain ⟨a,b⟩ := abs_lt.mp hn
  obtain ⟨p,q⟩ := edge_bounds hm
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem endpoint_square (hz : 0<z) (w : Word) :
    Tendsto (fun n => (draw hz n).mean fun u => endpoint (w++u)^2)
      atTop (𝓝 (1/3:ℝ)) := (endpoint_uniform hz).second w endpoint_mem

end

end CollatzAnalysis.Mixing
