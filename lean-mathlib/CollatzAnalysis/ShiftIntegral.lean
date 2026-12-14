module

public import CollatzAnalysis.ShiftSizes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Why the weighted combination has a limit

Take a continuous function $g$ with values in $[0,1]$ and
write $F(x)=\int_0^x g(u)\,du$. Assume, on the positive
half-line only, that
$$
 (1+r)g(x)\le g(x+a)+r g(x-b).
$$
The integral of the right side minus the left side between
$x$ and $y$ is the change of a quantity involving just two
short intervals,
$$
 J(x)=F(x+a)-F(x)+r(F(x-b)-F(x)).
$$
Thus $J$ increases weakly. It is bounded since the two
intervals have fixed length. This supplies the key hypothesis
for the preceding increment argument.
-/

@[expose] public section

namespace CollatzAnalysis.Shifts

open Filter Topology Real intervalIntegral

noncomputable def area (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, g u

def RangeOne (g : ℝ → ℝ) := ∀ x, 0≤g x ∧ g x≤1

def BelowAverage (g : ℝ → ℝ) (a b r : ℝ) :=
  ∀ x, 0≤x → (1+r)*g x ≤ g (x+a) + r*g (x-b)

variable {g : ℝ → ℝ} {a b r : ℝ}

theorem area_diff (h : Continuous g) (x y : ℝ) :
    area g y - area g x = ∫ u in x..y, g u := by
  rw [sub_eq_iff_eq_add',area,area,
    integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]

theorem area_slope (h : Continuous g) (s : RangeOne g) : UnitSlope (area g) := by
  intro x d
  rw [jump,area_diff h]
  have j := norm_integral_le_of_norm_le_const (a:=x) (b:=x+d) (f:=g) (C:=1)
    (fun i _ => by rw [Real.norm_eq_abs,abs_of_nonneg (s i).1]; exact (s i).2)
  simpa only [Real.norm_eq_abs,add_sub_cancel_left,one_mul] using j

theorem drift_mono (h : Continuous g) (s : BelowAverage g a b r) {x y : ℝ}
    (p : 0≤x) (le : x≤y) :
    drift (area g) a b r x ≤ drift (area g) a b r y := by
  have ha : Continuous (fun i => g (i+a)) := h.comp (continuous_id.add continuous_const)
  have hb : Continuous (fun i => g (i+ -b)) := h.comp (continuous_id.add continuous_const)
  have low (i : ℝ) (hi : i ∈ Set.Icc x y) :
      (1+r)*g i ≤ g (i+a)+r*g (i+ -b) := by
    rw [← sub_eq_add_neg]
    exact s i (p.trans hi.1)
  have t := integral_mono_on (μ:=MeasureTheory.volume) le
    ((h.intervalIntegrable _ _).const_mul (1+r))
    ((ha.intervalIntegrable _ _).add ((hb.intervalIntegrable _ _).const_mul r)) low
  rw [integral_add (ha.intervalIntegrable _ _) ((hb.intervalIntegrable _ _).const_mul _),
    integral_const_mul,integral_const_mul,integral_comp_add_right,integral_comp_add_right,
    ← area_diff h,← area_diff h,← area_diff h] at t
  unfold drift jump
  linarith only [t]

theorem drift_limit (h : Continuous g) (s : RangeOne g) (v : BelowAverage g a b r)
    (rp : 0<r) :
    ∃ L, Tendsto (drift (area g) a b r) atTop (𝓝 L) := by
  let k := fun x => drift (area g) a b r (max x 0)
  have mono : Monotone k := fun i j ij =>
    drift_mono h v (le_max_right _ _) (max_le_max ij le_rfl)
  have bdd : BddAbove (Set.range k) := by
    refine ⟨|a|+r*|(-b)|,?_⟩
    rintro _ ⟨x,rfl⟩
    have slope := area_slope h s
    exact add_le_add (abs_le.mp (slope _ _)).2
      (mul_le_mul_of_nonneg_left (abs_le.mp (slope _ _)).2 rp.le)
  refine ⟨_,(tendsto_atTop_ciSup mono bdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x p
  simp only [k,max_eq_left p]

/-!
## Recovering values from integrals

We only need one-sided control on short intervals. Suppose
$g(x+d)\le e^d g(x)$ for $d\ge0$. The mean on the interval
to the right gives a lower bound on $g(x)$ after multiplying
by $e^{-d}$. The mean on the left gives an upper bound
after multiplying by $e^d$. Letting $d$ decrease to zero
will squeeze the two bounds together.
-/

def Growth (g : ℝ → ℝ) := ∀ x y, x≤y → g y ≤ exp (y-x)*g x

theorem window_bounds (h : Continuous g) (s : RangeOne g) (u : Growth g)
    {d : ℝ} (dp : 0<d) (x : ℝ) :
    exp (-d)*(jump (area g) d x/d) ≤ g x ∧
    g x ≤ exp d*(jump (area g) d (x-d)/d) := by
  have hi (t : ℝ) (ht : t ∈ Set.Icc x (x+d)) : g t ≤ exp d*g x := by
    apply le_trans (u x t ht.1)
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [ht.2])) (s _).1
  have lo (t : ℝ) (ht : t ∈ Set.Icc (x-d) x) : exp (-d)*g x ≤ g t := by
    have h₁ := (u t x ht.2).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [ht.1] : x-t ≤ d)) (s _).1)
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact h₁
  have a := integral_mono_on (μ:=MeasureTheory.volume) (show x≤x+d by linarith)
    (h.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hi
  have b := integral_mono_on (μ:=MeasureTheory.volume) (show x-d≤x by linarith)
    (continuous_const.intervalIntegrable _ _) (h.intervalIntegrable _ _) lo
  rw [← area_diff h,integral_const,add_sub_cancel_left,smul_eq_mul] at a
  rw [← area_diff h,integral_const,sub_sub_cancel,smul_eq_mul,exp_neg] at b
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),div_le_iff₀ dp,jump,jump,sub_add_cancel]
  constructor
  · rwa [mul_comm d] at a
  field_simp at b ⊢
  linarith only [b]

theorem recover (h : Continuous g) (s : RangeOne g) (u : Growth g)
    {c : ℝ} (small : ∀ ε : ℝ, 0<ε → ∃ d : ℝ, 0<d ∧ d<ε ∧ Length (area g) c d) :
    Tendsto g atTop (𝓝 c) := by
  have near (ε : ℝ) (ep : 0<ε) : ∃ d : ℝ, 0<d ∧
      |exp d*c-c|<ε ∧ |exp (-d)*c-c|<ε ∧
      Tendsto (fun x => jump (area g) d x/d) atTop (𝓝 c) := by
    have hg : Continuous (fun y : ℝ => exp y*c) := continuous_exp.mul continuous_const
    obtain ⟨δ,p,v⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x:=0)) ε ep
    obtain ⟨d,q,l,f⟩ := small δ p
    have a : dist d 0 < δ := by rwa [Real.dist_eq,sub_zero,abs_of_pos q]
    have b : dist (-d) 0 < δ := by simpa only [Real.dist_eq,sub_zero,abs_neg] using a
    refine ⟨d,q,?_,?_,?_⟩
    · simpa only [Real.dist_eq,exp_zero,one_mul] using v a
    · simpa only [Real.dist_eq,exp_zero,one_mul] using v b
    unfold Length at f
    simpa only [mul_div_cancel_left₀ _ q.ne'] using f.div_const d
  apply tendsto_order.mpr
  constructor
  · intro l lt
    obtain ⟨d,dp,_,ne,t⟩ := near (c-l) (sub_pos.mpr lt)
    have gt : l < exp (-d)*c := by linarith only [(abs_lt.mp ne).1]
    filter_upwards [(t.const_mul (exp (-d))).eventually_const_lt gt] with x hx
    exact hx.trans_le (window_bounds h s u dp x).1
  intro l lt
  obtain ⟨d,dp,ne,_,t⟩ := near (l-c) (sub_pos.mpr lt)
  have le : exp d*c < l := by linarith only [(abs_lt.mp ne).2]
  have z := (t.comp (shift_bot tendsto_id d)).const_mul (exp d)
  filter_upwards [z.eventually_lt_const le] with x hx
  exact (window_bounds h s u dp x).2.trans_lt hx

theorem two_shifts (h : Continuous g) (s : RangeOne g) (u : Growth g)
    (ap : 0<a) (bp : 0<b) (p : 0<r) (free : Separate a b)
    (d : a-r*b≠0) (v : BelowAverage g a b r) :
    ∃ c : ℝ, 0≤c ∧ c≤1 ∧ Tendsto g atTop (𝓝 c) := by
  obtain ⟨L,hd⟩ := drift_limit h s v p
  let c := L/(a-r*b)
  have f := area_slope h s
  have ha : Length (area g) c a := jump_limit hd f p ap bp d
  have hb : Length (area g) c (-b) := reverse_limit hd f p ap bp d
  have t := recover h s u (c:=c) fun _ ep => short_length ap bp free ha
    (by simpa only [neg_neg] using hb.neg) ep
  exact ⟨c,ge_of_tendsto' t (fun x => (s x).1),le_of_tendsto' t (fun x => (s x).2),t⟩

end CollatzAnalysis.Shifts
