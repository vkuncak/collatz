import CollatzAnalysis.HighTail

/-!
# A second interpretation of the same constant

Count the ternary roots for which **some** inverse path
has multiplier strictly above $s$. We take all paths of
length at most $t$, then let $t$ grow. The fraction $P(s)$
has a different normalization from $E(s)$. One counts roots.
The other counts terminal values in the forward table.

No derivative or assumption that $P$ has a density is needed.
For $0<x<y$, subtraction of two excesses puts the difference
quotient between $P(y)$ and $P(x)$. A ratio $y/x$ close to
one will give the exponent two for $P$ and exactly the same
constant as for $E$.
-/

namespace CollatzAnalysis.Visits

open Collatz Collatz.FirstRows Filter Topology

noncomputable def chance (t : ℕ) (s : ℝ) :=
  average t (fun i => if s < U t i then 1 else 0)

noncomputable def P (s : ℝ) := ⨆ t, chance t s

theorem chance_bounds (t : ℕ) (s : ℝ) :
    0 ≤ chance t s ∧ chance t s ≤ 1 := by
  constructor
  · apply (average_const t 0).symm.le.trans
    apply average_le
    intro y
    split <;> norm_num
  apply le_trans _ (average_const t 1).le
  apply average_le
  intro y
  split <;> norm_num

theorem chance_limit (s : ℝ) : Tendsto (fun t => chance t s) atTop (𝓝 (P s)) := by
  apply tendsto_atTop_ciSup
  · apply average_increasing (f:=fun u => if s < u then 1 else 0)
    intro a b le
    dsimp only
    split_ifs <;> norm_num
    linarith
  refine ⟨1,?_⟩
  rintro _ ⟨t,rfl⟩
  exact (chance_bounds _ _).2

theorem chance_step {s : ℝ} (p : 1≤s) (t : ℕ) :
    chance (t+1) s ≤ chance t (2*s) + chance t (2*s/3)/3 := by
  let f := fun u => if 2*s<u then (1:ℝ) else 0
  let g := fun u => if 2*s/3<u then (1:ℝ) else 0
  have bound (y : ℕ) : (if s < U (t+1) y then (1:ℝ) else 0) ≤
      f (U t (2*y)) + if y%3=2 then g (U t (prior y)) else 0 := by
    rw [U_step]
    unfold f g
    split_ifs <;> norm_num <;> simp only [lt_max_iff] at * <;> grind
  apply le_trans (average_le (t:=t+1) bound)
  rw [average_add,average_even t f,average_odd t g]
  exact le_rfl

theorem chance_bound (t : ℕ) {s : ℝ} (p : 0<s) : chance t s ≤ 1/s^2 := by
  by_cases le : s≤1
  · exact (chance_bounds t s).2.trans ((le_div_iff₀ (by positivity)).mpr (by nlinarith))
  induction t generalizing s with
  | zero =>
    have f : ¬s<1 := by linarith
    simp [chance,average,U,profile,f]
    positivity
  | succ t ih =>
    have pos : 0<2*s/3 := by positivity
    have q : chance t (2*s/3) ≤ 1/(2*s/3)^2 := by
      by_cases sm : 2*s/3≤1
      · exact (chance_bounds _ _).2.trans ((le_div_iff₀ (by positivity)).mpr (by nlinarith))
      exact ih pos sm
    calc
      _ ≤ _ := chance_step (by linarith : 1≤s) t
      _ ≤ 1/(2*s)^2+(1/(2*s/3)^2)/3 := by gcongr; exact ih (by positivity) (by linarith)
      _ = _ := by field_simp; ring

theorem P_bound {s : ℝ} (p : 0<s) : P s ≤ 1/s^2 := ciSup_le fun t => chance_bound t p

theorem excess_secant {x y : ℝ} (le : x≤y) (t : ℕ) :
    (y-x)*chance t y ≤ excess t x - excess t y ∧
      excess t x - excess t y ≤ (y-x)*chance t x := by
  have a (s : ℝ) :
      (y-x)*chance t s + excess t y =
        average t (fun i => (y-x)*(if s < U t i then 1 else 0)+max (U t i-y) 0) := by
    rw [average_add,average_scale]; rfl
  rw [le_sub_iff_add_le,sub_le_iff_le_add,a,a]
  constructor <;> apply average_le <;> intro i <;>
    rcases le_total (U t i) x with u|u <;> rcases le_total (U t i) y with v|v <;>
    split_ifs <;> simp only [mul_zero,mul_one] <;> grind

theorem secant {x y : ℝ} (p : 0<x) (le : x≤y) :
    (y-x)*P y ≤ E x-E y ∧ E x-E y ≤ (y-x)*P x := by
  have h := (excess_limit p.le).sub (excess_limit (p.le.trans le))
  exact ⟨le_of_tendsto_of_tendsto' ((chance_limit y).const_mul (y-x)) h
      (fun t => (excess_secant le t).1),
    le_of_tendsto_of_tendsto' h ((chance_limit x).const_mul (y-x))
      (fun t => (excess_secant le t).2)⟩

theorem dilation {K q : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) (p : 0<q) :
    Tendsto (fun s => s*E (q*s)) atTop (𝓝 (K/q)) := by
  refine ((l.comp (tendsto_id.const_mul_atTop p)).div_const q).congr' ?_
  filter_upwards with s
  simp only [Function.comp_apply,id]
  field_simp

theorem multiplier_limit {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun s => s^2*P s) atTop (𝓝 K) := by
  have at_one : Tendsto (fun q : ℝ => K/q) (𝓝 1) (𝓝 K) := by
    simpa only [Pi.div_def,id,div_one] using (tendsto_const_nhds (x:=K)).div (tendsto_id (x:=𝓝 (1:ℝ))) (by norm_num)
  apply tendsto_order.mpr
  constructor
  · intro z h
    have good := (at_one.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 1))).eventually_const_lt h
    obtain ⟨q,v,u⟩ := (good.and self_mem_nhdsWithin).exists
    change 1<q at u
    have p : 0<q := by linarith
    have m := (l.sub (dilation l p)).div_const (q-1)
    have val : (K-K/q)/(q-1) = K/q := by field_simp
    rw [val] at m
    filter_upwards [m.eventually_const_lt v,eventually_gt_atTop (0:ℝ)] with s f sp
    apply f.trans_le
    rw [div_le_iff₀ (by linarith : 0<q-1)]
    have e := (secant sp (show s≤q*s by nlinarith)).2
    nlinarith only [mul_le_mul_of_nonneg_left e sp.le]
  intro z h
  have good := (at_one.mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1))).eventually_lt_const h
  have g := ((eventually_gt_nhds (zero_lt_one : (0:ℝ)<1))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Iio 1))
  obtain ⟨q,⟨v,p⟩,u⟩ := ((good.and g).and self_mem_nhdsWithin).exists
  change q<1 at u
  have m := ((dilation l p).sub l).div_const (1-q)
  have val : (K/q-K)/(1-q) = K/q := by field_simp
  rw [val] at m
  filter_upwards [m.eventually_lt_const v,eventually_gt_atTop (0:ℝ)] with s f sp
  apply lt_of_le_of_lt _ f
  rw [le_div_iff₀ (by linarith : 0<1-q)]
  have e := (secant (mul_pos p sp) (show q*s≤s by nlinarith)).1
  nlinarith only [mul_le_mul_of_nonneg_left e sp.le]

theorem two_tails :
    ∃ K : ℝ, 0≤K ∧ K≤1 ∧ Tendsto (fun s => s*E s) atTop (𝓝 K) ∧
      Tendsto (fun s => s^2*P s) atTop (𝓝 K) := by
  obtain ⟨k,p,q,h⟩ := high_tail
  exact ⟨k,p,q,h,multiplier_limit h⟩

end CollatzAnalysis.Visits
