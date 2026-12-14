import CollatzAnalysis.ExitMark

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real

/-!
# Prices for an agreement and a disagreement

Write $q=1/(1+z)$ and $p=z/(1+z)$. Charge a pair of
words the geometric mean of their weights. The two
matching branches cost $q,p$ and the two mismatches
each cost $\sqrt{pq}$. Above the drift threshold the
following inequalities hold simultaneously for small
positive $t$ and some $k>1$ close to one:
$$
  q(2k)^t+p(2k/3)^t<1,\qquad 2\sqrt{pq}(2k)^t<1 .
$$
The factor $k$ absorbs an additive error of at most one
when the normalized offset is sufficiently large.
-/

def fallChance (z : ℝ) := 1/(1+z)
def crossChance (z : ℝ) := √z/(1+z)

theorem favored {z : ℝ} (hz : 0<z) (d : 0<drift z) : 1<z := by
  rw [drift_eq hz] at d
  have a := (lt_div_iff₀ (by positivity : 0<(1:ℝ)+z)).mp d
  nlinarith [kappa_bounds.2]

theorem cross_gap {z : ℝ} (hz : 1<z) : 2*crossChance z<1 := by
  have t : 0<z := by linarith
  have u : 1<√z := by nlinarith [sq_sqrt t.le,sqrt_nonneg z]
  have s := sq_pos_of_pos (sub_pos.mpr u)
  rw [crossChance,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [sq_sqrt t.le]

theorem pair_tilt {z : ℝ} (hz : 0<z) (d : 0<drift z) :
    ∃ r, 0<r ∧ tilt z r<1 ∧ 2*crossChance z*exp r<1 := by
  have g : ∀ᶠ x : ℝ in 𝓝[>] 0, slope (tilt z) 0 x < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp (tilt_deriv hz)).mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (gt_mem_nhds (neg_neg_of_pos d))
  have a : ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x := self_mem_nhdsWithin
  have c : ContinuousAt (fun r => 2*crossChance z*exp r) 0 := by fun_prop
  have b : ∀ᶠ x : ℝ in 𝓝[>] 0, 2*crossChance z*exp x<1 :=
    eventually_nhdsWithin_of_eventually_nhds (c.eventually (gt_mem_nhds
      (by simpa using cross_gap (favored hz d))))
  obtain ⟨x,hx,j,m⟩ := (a.and (b.and g)).exists
  rw [slope_def_field,tilt_zero hz,sub_zero,div_lt_iff₀ hx] at m
  exact ⟨x,hx,by linarith,j⟩

theorem pair_powers (r : ℝ) :
    (2:ℝ)^(r/log 2) = exp r ∧
    (2/3:ℝ)^(r/log 2) = exp (-r*(kappa-1)) := by
  have t : 0<log 2 := log_pos (by norm_num)
  rw [rpow_def_of_pos (by norm_num),rpow_def_of_pos (by norm_num),
    log_div (by norm_num) (by norm_num)]
  unfold kappa lg logb
  push_cast
  constructor <;> congr 1 <;> field_simp
  ring

def matchCost (z t k : ℝ) :=
  fallChance z*(2*k)^t + riseChance z*(2*k/3)^t

def crossCost (z t k : ℝ) := 2*crossChance z*(2*k)^t

theorem prices {z : ℝ} (hz : 0<z) (d : 0<drift z) :
    ∃ t k : ℝ, 0<t ∧ 1<k ∧ matchCost z t k<1 ∧ crossCost z t k<1 := by
  obtain ⟨r,hr,a,b⟩ := pair_tilt hz d
  let t := r/log 2
  have h : 0<t := div_pos hr (log_pos (by norm_num))
  have m : matchCost z t 1<1 := by
    rw [matchCost,mul_one,(pair_powers r).1,(pair_powers r).2,riseChance,fallChance]
    convert a using 1
    unfold tilt
    ring
  have n : crossCost z t 1<1 := by
    rwa [crossCost,mul_one,(pair_powers r).1]
  have f : ContinuousAt (matchCost z t) 1 := by
    unfold matchCost
    fun_prop (disch := norm_num)
  have g : ContinuousAt (crossCost z t) 1 := by
    unfold crossCost
    fun_prop (disch := norm_num)
  have j : ∀ᶠ x : ℝ in 𝓝[>] 1, 1<x := self_mem_nhdsWithin
  obtain ⟨k,hk,l,w⟩ := (j.and (eventually_nhdsWithin_of_eventually_nhds
    ((f.eventually (gt_mem_nhds m)).and (g.eventually (gt_mem_nhds n))))).exists
  exact ⟨t,k,h,hk,l,w⟩

def rebate (z : ℝ) := fallChance z/2

theorem rebate_range {z : ℝ} (h : 1<z) :
    0<rebate z ∧ rebate z≤1 ∧ 2*rebate z≤fallChance z ∧ 2*rebate z≤riseChance z := by
  have p : 0<z := by linarith
  have a : 0<fallChance z := by unfold fallChance;positivity
  have b : fallChance z≤riseChance z := div_le_div_of_nonneg_right h.le (by positivity)
  have c : fallChance z+riseChance z=1 := by
    rw [fallChance,riseChance,← add_div,div_self (by positivity)]
  unfold rebate
  constructor <;> [linarith;constructor <;> [linarith;constructor <;> linarith]]

structure Prices (z : ℝ) where
  t : ℝ
  k : ℝ
  R : ℝ
  ε : ℝ
  L : ℕ
  bias : 1<z
  power : 0<t
  margin : 1<k
  size : 0<R
  loss : 0<ε
  half : ε≤1/2
  high : ∀ y : ℝ, R≤y → y≤k*(y-1)
  agree : matchCost z t k≤1-2*ε
  differ : crossCost z t k≤1-2*ε
  force : ∀ x d : ℝ, |d|≤1 → (1/2≤|d| ∨ (d=0 ∧ 1/2≤|x|)) →
    rebate z^L≤mark R (rebate z) L x d

theorem prices_exist {z : ℝ} (hz : 0<z) (d : 0<drift z) :
    Nonempty (Prices z) := by
  obtain ⟨t,k,a,b,e,g⟩ := prices hz d
  have kz : 0<k := by linarith
  have k1 := sub_pos.mpr b
  let R := k/(k-1)
  have h := favored hz d
  obtain ⟨p,q,_⟩ := rebate_range h
  obtain ⟨L,w⟩ := mark_uniform R p.le q
  let ε := min (1/2) ((1-max (matchCost z t k) (crossCost z t k))/2)
  have s : 0<1-max (matchCost z t k) (crossCost z t k) := sub_pos.mpr (max_lt e g)
  have l : ε≤(1-max (matchCost z t k) (crossCost z t k))/2 := min_le_right ..
  refine ⟨⟨t,k,R,ε,L,h,a,b,div_pos kz k1,?_,min_le_left ..,?_,?_,?_,w⟩⟩
  · unfold ε
    exact lt_min (by norm_num) (by positivity)
  · intro y u
    have v := (div_le_iff₀ k1).mp u
    nlinarith
  · linarith [le_max_left (matchCost z t k) (crossCost z t k)]
  · linarith [le_max_right (matchCost z t k) (crossCost z t k)]

end

end CollatzAnalysis.Survival
