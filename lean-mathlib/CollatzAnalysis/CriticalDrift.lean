import CollatzAnalysis.PositiveDrift

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Real Mixing

/-!
# Exactly zero drift

To see why no positive proportion can persist here,
start a walk with one extra unit of score. On each
prefix with nonnegative score $D$ give it value
$1-\exp(-r(1+D))$. Give rejected paths value zero,
where for this estimate rejection means going below
score zero. As the biggest downward jump is one, we
can set the value to zero at that step without increasing it.

For $r>0$ the tilt is now strictly greater than one.
If the surviving proportion stayed above the initial
value $1-e^{-r}$, the mean value would eventually
become negative. We can take $r$ arbitrarily small.
-/

theorem snoc_ballot (w : Word) (b : Bool) :
    Ballot (w++[b]) ↔ Ballot w ∧ 0≤score (w++[b]) := by
  constructor
  · intro a
    exact ⟨a.prefix,score_nonneg a⟩
  rintro ⟨a,c⟩ p u e
  cases u using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at e
    rw [← e]
    exact (score_iff _).mp c
  | append_singleton u i =>
    rw [← List.append_assoc] at e
    have h : w=p++u := (List.append_inj e (by simpa [← Nat.add_assoc] using congrArg List.length e)).1
    exact a _ _ h

def pot (r : ℝ) (w : Word) := if Ballot w then 1-exp (-r*(1+score w)) else 0

def value (z r : ℝ) (n : ℕ) := ∑ w ∈ words n, wt z w*pot r w

theorem value_mean {z : ℝ} (hz : 0<z) (r : ℝ) (n : ℕ) :
    value z r n = (draw hz n).mean (pot r) := by
  rw [value,Law.mean]
  change _ = ∑ _ ∈ words n, _
  apply sum_congr rfl
  intro w hw
  simp only [wt,draw,mem_words.mp hw]

theorem pot_nonneg {r : ℝ} (a : 0<r) (w : Word) : 0≤pot r w := by
  unfold pot
  split
  · rename_i h
    apply sub_nonneg.mpr
    rw [exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [score_nonneg h])
  exact le_rfl

theorem value_nonneg {z r : ℝ} (hz : 0<z) (a : 0<r) (n : ℕ) : 0≤value z r n := by
  rw [value_mean hz]
  exact Law.ge _ (fun _ _ => pot_nonneg a _)

theorem pot_step {r : ℝ} (a : 0<r) (w : Word) (b : Bool) :
    pot r (w++[b]) ≤ flag Ballot w - (flag Ballot w-pot r w)*factor r [b] := by
  rw [pot,snoc_ballot,flag,pot]
  by_cases h : Ballot w
  · simp only [h,ite_true,true_and,sub_sub_cancel]
    have e : exp (-r*(1+score (w++[b]))) = exp (-r*(1+score w))*factor r [b] := by
      rw [factor,← exp_add,score_append]
      congr 1
      ring
    rw [← e]
    split
    · exact le_rfl
    have d : -1≤score [b] := by cases b <;> simp; linarith [kappa_bounds.1]
    apply sub_nonneg.mpr
    rw [exp_le_one_iff,score_append]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [score_nonneg h])
  simp [h]

theorem mean_step {z r : ℝ} (hz : 0<z) (a : 0<r) (w : Word) :
    (draw hz 1).mean (fun v => pot r (w++v)) ≤
      flag Ballot w - (flag Ballot w-pot r w)*tilt z r := by
  rw [← pow_one (tilt z r),← factor_mean hz r 1,← Law.lmul]
  have h := (draw hz 1).const (flag Ballot w)
  conv => rhs;lhs;rw [← h]
  rw [← Law.sub]
  apply Law.mono
  intro v hv
  have l := mem_words.mp hv
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp l
  exact pot_step a _ _

theorem value_step {z r : ℝ} (hz : 0<z) (a : 0<r) (n : ℕ) :
    value z r (n+1) ≤ mass z Ballot n - (mass z Ballot n - value z r n)*tilt z r := by
  rw [value_mean hz,value_mean hz,mass_mean hz,draw_split,← Law.sub,← Law.rmul,← Law.sub]
  exact Law.mono _ (fun w _ => mean_step hz a w)

theorem value_zero (z r : ℝ) : value z r 0 = 1-exp (-r) := by
  have q : Ballot [] := by
    intro u v h
    have : u=[] := (List.append_eq_nil_iff.mp h.symm).1
    simp [this,ones]
  simp [value,words,wt,pot,q,ones]

theorem tilt_critical {z r : ℝ} (hz : 0<z) (d : drift z=0) (hr : 0<r) :
    1 < tilt z r := by
  rw [drift_eq hz,div_eq_zero_iff] at d
  have a := d.resolve_right (by positivity)
  rw [tilt,lt_div_iff₀ (by positivity)]
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (-r*(kappa-1))) hz.le
  linarith [congrArg (r*·) a,add_one_lt_exp hr.ne']

theorem potential_bound {z r c : ℝ} (hz : 0<z) (a : 0<r) (t : 1≤tilt z r)
    {n : ℕ} (h : c≤wins z n) :
    c-value z r n ≥ tilt z r ^ n * (c-(1-exp (-r))) := by
  induction n with
  | zero => simp [value_zero]
  | succ n ih =>
    have q := h.trans (wins_le hz (Nat.le_succ n))
    have b : c≤mass z Ballot n := q.trans (mass_mono hz _ (fun _ u => u.ballot))
    rw [pow_succ',mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (ih q) (tilt_pos hz _).le)
    nlinarith [value_step hz a n]

theorem endpoint_upper {z r : ℝ} (hz : 0<z) (hr : 0<r) (a : 1≤tilt z r) (n : ℕ) :
    (tilt z r ^ n - 1)*wins z n ≤ tilt z r ^ n*(1-exp (-r)) := by
  linarith [potential_bound hz hr a (le_refl (wins z n)),value_nonneg hz hr n]

theorem critical_vanish {z : ℝ} (hz : 0<z) (d : drift z=0) :
    Tendsto (wins z) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b l => Eventually.of_forall
    (fun n => l.trans_le (mass_nonneg hz Live n)),?_⟩
  intro b hb
  let r := b/2
  have q : 0<r := by unfold r;linarith
  have j : 0<b-(1-exp (-r)) := by
    have := add_one_le_exp (-r)
    unfold r at *
    linarith
  have a := tilt_critical hz d q
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt a).eventually
    (eventually_gt_atTop (b/(b-(1-exp (-r)))))] with n h
  by_contra! e
  have m := potential_bound hz q a.le e
  have k := (div_lt_iff₀ j).mp h
  linarith [value_nonneg hz q n]

theorem threshold {z : ℝ} (hz : 0<z) :
    (∃ c : ℝ, 0<c ∧ ∀ n, c≤wins z n) ↔ 1<riseChance z * kappa := by
  rw [← sub_pos]
  change _ ↔ 0<drift z
  refine ⟨?_,positive_share hz⟩
  rintro ⟨c,a,h⟩
  by_contra! b
  have t : Tendsto (wins z) atTop (𝓝 0) := by
    rcases b.eq_or_lt with d|d
    · exact critical_vanish hz d
    obtain ⟨f,i,j,g⟩ := negative_drift hz d
    exact squeeze_zero (mass_nonneg hz Live) g (tendsto_pow_atTop_nhds_zero_of_lt_one i.le j)
  obtain ⟨n,e⟩ := (t.eventually (gt_mem_nhds a)).exists
  exact not_lt_of_ge (h n) e

theorem squares_survive : ∃ c : ℝ, 0<c ∧ ∀ n, c≤wins 9 n := by
  apply (threshold (by norm_num : (0:ℝ)<9)).mpr
  rw [riseChance]
  linarith [kappa_strict.1]

end

end CollatzAnalysis.Survival
