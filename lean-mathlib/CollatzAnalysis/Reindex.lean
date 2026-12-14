import CollatzAnalysis.BinomialMidpoint

/-!
# A sequence lemma for changing clocks

Suppose a limit has been proved at every integer time with
arbitrary side data, subject to convergence of a statistic.
Allow the time itself to be a sequence tending to infinity,
possibly with repetitions or reversals. One reference choice
of valid side data suffices to transfer the result.

If a target neighborhood fails along the new clock, pick
one failing sample for each offending time. Fill the other
times with the reference choice. Samples attached to large
times necessarily have large indices, since a finite initial
segment of the sequence has bounded times.
-/

namespace CollatzAnalysis

open Filter

theorem along_clock {α β γ : Type*} {g : ℕ → α → β} {f : ℕ → α → γ}
    {l : Filter β} {k : Filter γ} {x₀ x : ℕ → α} {t : ℕ → ℕ}
    (base : Tendsto (fun n => g n (x₀ n)) atTop l)
    (rule : ∀ y : ℕ → α, Tendsto (fun n => g n (y n)) atTop l →
      Tendsto (fun n => f n (y n)) atTop k)
    (time : Tendsto t atTop atTop) (limit : Tendsto (fun i => g (t i) (x i)) atTop l) :
    Tendsto (fun i => f (t i) (x i)) atTop k := by
  classical
  apply tendsto_def.mpr
  intro V hv
  let bad (n : ℕ) := ∃ i, t i=n ∧ f n (x i) ∉ V
  let y (n : ℕ) := if h : bad n then x (Classical.choose h) else x₀ n
  have h : Tendsto (fun n => g n (y n)) atTop l := by
    apply tendsto_def.mpr
    intro W hw
    obtain ⟨N,r⟩ := eventually_atTop.mp (limit.eventually hw)
    filter_upwards [base.eventually hw,eventually_ge_atTop
      ((Finset.range N).sup t+1)] with n hn top
    change g n (y n) ∈ W
    by_cases b : bad n
    · have a := (Classical.choose_spec b).1
      have z : N ≤ Classical.choose b := by
        by_contra! q
        have d := Finset.le_sup (f:=t) (Finset.mem_range.mpr q)
        omega
      rw [show y n=x (Classical.choose b) by simp [y,b]]
      have r' := r _ z
      rw [a] at r'
      exact r'
    rw [show y n=x₀ n by simp [y,b]]
    exact hn
  filter_upwards [time.eventually ((rule y h).eventually hv)] with i hi
  change f (t i) (x i) ∈ V
  by_contra q
  have b : bad (t i) := ⟨i,rfl,q⟩
  have a : f (t i) (y (t i)) ∈ V := hi
  rw [show y (t i)=x (Classical.choose b) by simp [y,b]] at a
  exact (Classical.choose_spec b).2 a

open Real Topology Visits

theorem moving_profile {x : ℕ → ℝ} {t : ℕ → ℕ} {K z q : ℝ}
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (cl : BinomialLimit z q) (time : Tendsto t atTop atTop)
    (h : Tendsto (fun n => (x n-speed*t n)/width (t n)) atTop (𝓝 z)) :
    Tendsto (fun n => area (t n) (x n)) atTop (𝓝 (K*q)) := by
  refine along_clock (g:=fun n v => (v-speed*n)/width n) (f:=area)
    (x₀:=fun n => z*width n+speed*n) ?_ (fun _ e => (profile_transition l cl e).1) time h
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  rw [add_sub_cancel_right,mul_div_cancel_right₀ _ (width_pos n).ne']

end CollatzAnalysis
