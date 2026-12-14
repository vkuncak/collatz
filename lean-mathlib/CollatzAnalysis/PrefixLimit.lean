import CollatzAnalysis.CriticalDrift
import CollatzAnalysis.FrozenRows

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Mixing

/-!
# A reusable limit for tests on prefixes

A property is inherited by prefixes if a word passing the
test has every prefix passing too. Its probability at length
$n$ decreases to a number $c$. Suppose a measurement in
$[0,1]$ has limiting mean $a$ after *every fixed initial
word*. Then the mean of the measurement, with failed words
assigned zero, tends to $ca$.

The proof first stops testing at a fixed prefix length $k$.
The cost of doing so at time $n$ is at most the drop in
the passing probability from $k$ to $n$. This also works
when the limit of the passing probabilities is zero.
-/

def PrefixClosed (P : Word → Prop) : Prop := ∀ {u v : Word}, P (u++v) → P u

def share (z : ℝ) (P : Word → Prop) := ⨅ n, mass z P n

variable {z : ℝ} {P : Word → Prop}

def observed (hz : 0<z) (P : Word → Prop) (f : Word → ℝ) (n : ℕ) :=
  (draw hz n).mean (fun w => flag P w * f w)

theorem flag_prefix (p : PrefixClosed P) (u v : Word) :
    flag P (u++v) ≤ flag P u := by
  unfold flag
  split
  · rename_i h
    simp [p h]
  split <;> norm_num

theorem probability_anti (hz : 0<z) (p : PrefixClosed P) : Antitone (mass z P) := by
  intro i j l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [mass_mean hz,mass_mean hz,draw_split]
  exact Law.mono _ fun w _ => Law.le _ fun v _ => flag_prefix p w v

theorem probability_limit (hz : 0<z) (p : PrefixClosed P) :
    Tendsto (mass z P) atTop (𝓝 (share z P)) := by
  apply tendsto_atTop_ciInf (probability_anti hz p)
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact mass_nonneg hz P n

def early (hz : 0<z) (P : Word → Prop) (f : Word → ℝ) (k n : ℕ) :=
  (draw hz k).mean fun u => flag P u * (draw hz n).mean fun v => f (u++v)

theorem early_limit (hz : 0<z) {f : Word → ℝ} {a : ℝ}
    (h : ∀ u, Tendsto (fun n => (draw hz n).mean fun v => f (u++v)) atTop (𝓝 a))
    (k : ℕ) : Tendsto (early hz P f k) atTop (𝓝 (mass z P k * a)) := by
  rw [mass_mean hz,← Law.rmul]
  apply Law.tendsto
  intro w _
  exact (h w).const_mul _

theorem early_bounds (hz : 0<z) (p : PrefixClosed P) {f : Word → ℝ}
    (e : ∀ w, 0≤f w ∧ f w≤1) (k n : ℕ) :
    observed hz P f (k+n) ≤ early hz P f k n ∧
      early hz P f k n - mass z P k ≤ observed hz P f (k+n) - mass z P (k+n) := by
  simp only [observed,early,mass_mean hz,draw_split]
  constructor
  · apply Law.mono
    intro u _
    rw [← Law.lmul]
    apply Law.mono
    intro v _
    exact mul_le_mul_of_nonneg_right (flag_prefix p u v) (e _).1
  rw [← Law.sub,← Law.sub]
  apply Law.mono
  intro u _
  conv => lhs; rhs; rw [← (draw hz n).const (flag P u)]
  rw [← Law.lmul,← Law.sub,← Law.sub]
  apply Law.mono
  intro v _
  nlinarith [flag_prefix p u v,(e (u++v)).2]

theorem prefix_limit (hz : 0<z) (p : PrefixClosed P) {f : Word → ℝ} {a : ℝ}
    (e : ∀ w, 0≤f w ∧ f w≤1)
    (h : ∀ u, Tendsto (fun n => (draw hz n).mean fun v => f (u++v)) atTop (𝓝 a)) :
    Tendsto (observed hz P f) atTop (𝓝 (share z P * a)) := by
  have q := probability_limit hz p
  apply tendsto_order.mpr
  constructor
  · intro b l
    have s := ((q.mul_const a).sub q).add_const (share z P)
    rw [sub_add_cancel] at s
    obtain ⟨k,j⟩ := (s.eventually (lt_mem_nhds l)).exists
    have v := (tendsto_add_atTop_iff_nat k).mpr q
    have t := ((early_limit (P:=P) hz h k).sub_const (mass z P k)).add v
    apply after_shift k
    filter_upwards [t.eventually (lt_mem_nhds j)] with n g
    change b<early hz P f k n-mass z P k+mass z P (n+k) at g
    rw [Nat.add_comm n k] at g ⊢
    linarith [(early_bounds hz p e k n).2]
  intro b l
  obtain ⟨k,j⟩ := ((q.mul_const a).eventually (gt_mem_nhds l)).exists
  apply after_shift k
  filter_upwards [(early_limit (P:=P) hz h k).eventually (gt_mem_nhds j)] with n g
  rw [Nat.add_comm]
  exact (early_bounds hz p e k n).1.trans_lt g

theorem restrict_uniform (hz : 0<z) (p : PrefixClosed P) {X : Word → ℝ}
    (s : Uniform hz X) (e : ∀ w, 0≤X w ∧ X w<1) (t : ℝ) :
    Tendsto (observed hz P (fun w => below t (X w))) atTop (𝓝 (share z P * clip t)) :=
  prefix_limit hz p (fun w => below_mem t (X w)) (fun u => s.limit e u t)

theorem live_closed : PrefixClosed Live := fun h => h.prefix

theorem share_pos (hz : 0<z) (d : 0<drift z) : 0<share z Live := by
  obtain ⟨c,b,h⟩ := positive_share hz d
  exact b.trans_le (le_ciInf (f:=mass z Live) h)

theorem live_start (hz : 0<z) (t : ℝ) :
    Tendsto (observed hz Live (fun w => below t (source w))) atTop
      (𝓝 (share z Live * clip t)) :=
  restrict_uniform hz live_closed (source_uniform hz) source_mem t

theorem live_end (hz : 0<z) (t : ℝ) :
    Tendsto (observed hz Live (fun w => below t (Mixing.endpoint w))) atTop
      (𝓝 (share z Live * clip t)) :=
  restrict_uniform hz live_closed (endpoint_uniform hz) endpoint_mem t

theorem live_square (hz : 0<z) :
    Tendsto (observed hz Live (fun w => Mixing.endpoint w^2)) atTop (𝓝 (share z Live * (1/3))) :=
  prefix_limit hz live_closed (fun w => ⟨sq_nonneg _,by
    nlinarith [(endpoint_mem w).1,(endpoint_mem w).2]⟩) (endpoint_square hz)

end

end CollatzAnalysis.Survival
