import CollatzAnalysis.ArrivalLaw

/-!
# A height test at the moment of discovery

For each distinct value $y$ let $j$ be the column where it
first appears. Put it on the lower side precisely when
$16^j y^4 < 27^j N^4$. This comparison of integers is equivalent
to $y < N e^{\gamma j}$. At time zero every start satisfies it.

In the limit the lower side contains half the total weight.
Restricting to discoveries by a fraction $a$ of the deadline
leaves a fraction $a/2$ of the total weight.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

def atDiscovery (N k : ℕ) := heightSum N 0 +
  ∑ i ∈ range k, ∑ y ∈ (fresh N i).filter
    (fun y => 16^(i+1)*y^4 < 27^(i+1)*N^4), y

theorem own_cut (N j y : ℕ) :
    (y:ℝ) < N*exp (speed*j) ↔ 16^j*y^4 < 27^j*N^4 := by
  have a : exp (speed*j)^4 = (27:ℝ)^j/16^j := by
    rw [← central_exp,← exp_natCast_mul]
    push_cast
    ring_nf
  rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg y) (by positivity) (by decide : 4≠0),
    mul_pow,a,← mul_div_assoc,lt_div_iff₀ (by positivity),mul_comm ((y:ℝ)^4),
    mul_comm ((N:ℝ)^4)]
  norm_cast

theorem atDiscovery_eq (N k : ℕ) :
    (atDiscovery N k:ℝ) = heightSum N 0 + picked N k (fun i => speed*(i+1:ℕ)) := by
  rw [atDiscovery,Nat.cast_add]
  simp only [picked,Nat.cast_sum,freshBelow,sum_filter,
    Nat.cast_ite,Nat.cast_zero,own_cut]

theorem initial_bound (N : ℕ) : (heightSum N 0:ℝ) ≤ (N:ℝ)^2 := by
  have h : destinations N 0 = range N := by
    ext y
    simp only [destinations,List.mem_toFinset,Collatz.FirstRows.all_seen,mem_range,
      Nat.le_zero]
    simp [Collatz.orbit]
  rw [heightSum,h]
  have e : ∑ i ∈ range N, i ≤ ∑ _i ∈ range N, N :=
    sum_le_sum (fun i h => le_of_lt (mem_range.mp h))
  simp only [sum_const,card_range,smul_eq_mul,← sq] at e
  exact_mod_cast e

variable {N k : ℕ → ℕ} {a : ℝ}

theorem Broad.initial (p : Broad N) :
    Tendsto (fun t => (heightSum (N t) 0:ℝ)/heightSum (N t) t) atTop (𝓝 0) := by
  have e : Tendsto (fun t => (heightSum (N t) 0:ℝ)/((N t:ℝ)^2*t)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_natCast_atTop_atTop.const_div_atTop 1)
    · exact Eventually.of_forall fun t => by positivity
    filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t h u
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr (initial_bound _))
      (by positivity)
  obtain ⟨L,h,_,l,_⟩ := Tilt.positive_tails
  have z := mul_pos speed_pos (show 0<L by linarith)
  have d := e.div (p.total l) z.ne'
  rw [zero_div] at d
  apply d.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t g r
  rw [Pi.div_apply,div_div_div_cancel_right₀ (show (N t:ℝ)^2*t≠0 by positivity)]

theorem Broad.own_prefix (p : Broad N)
    (le : ∀ᶠ t in atTop, k t≤t) (top : Tendsto k atTop atTop)
    (frac : Tendsto (fun t => (k t:ℝ)/t) atTop (𝓝 a)) :
    Tendsto (fun t => (atDiscovery (N t) (k t):ℝ) / heightSum (N t) t)
      atTop (𝓝 (a/2)) := by
  have e := p.initial.add (p.mid le top frac)
  rw [zero_add] at e
  apply e.congr
  intro t
  rw [atDiscovery_eq,add_div]

theorem Broad.own (p : Broad N) :
    Tendsto (fun t => (atDiscovery (N t) t:ℝ)/heightSum (N t) t) atTop (𝓝 (1/2)) := by
  apply p.own_prefix (k:=id) (Eventually.of_forall fun _ => le_rfl) tendsto_id
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t h
  exact (div_self (by positivity : (t:ℝ) ≠ 0)).symm

theorem own_half :
    Tendsto (fun t => (atDiscovery (2^t) t:ℝ)/heightSum (2^t) t) atTop (𝓝 (1/2)) :=
  dyadic.broad.own

end CollatzAnalysis.Table
