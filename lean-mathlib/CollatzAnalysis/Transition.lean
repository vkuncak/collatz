import CollatzAnalysis.BinomialBounds
import CollatzAnalysis.SplitWindow

/-!
# Transferring the binomial transition to both height statistics

The binomial calculation has no Collatz input. We state its
classical limit as an explicit premise, so the same proof works
with any supplied value at a specified point. If the binomial
upper tail there tends to $q$, the scaled excess and the scaled
fraction of roots both tend to $Kq$.

The normalization here divides by $\sqrt{t+1}$. At offset $z$
the corresponding standard normal upper tail starts at
$z/\sqrt v$, where $v$ is `spread`. In particular an input
of $1/2$ at zero gives a limit of exactly $K/2$.
-/

namespace CollatzAnalysis.Visits

open Real Filter Topology

/-- The only external limit required at offset $z$. The event is
$B_n\log 3-n\log 2\ge y$, for $B_n$ binomial with parameters
$n$ and $3/4$. See `bin_succ` for its recurrence. -/
def BinomialLimit (z q : ℝ) : Prop :=
  ∀ (n : ℕ → ℕ) (y : ℕ → ℝ), Tendsto n atTop atTop →
    Tendsto (fun t => (y t-speed*n t)/width (n t)) atTop (𝓝 z) →
    Tendsto (fun t => bin (n t) (y t)) atTop (𝓝 q)

theorem bin_nonneg (n : ℕ) (x : ℝ) : 0 ≤ bin n x := by
  induction n generalizing x with
  | zero => exact cut_nonneg 0 x
  | succ n ih =>
    rw [bin_succ]
    exact div_nonneg (add_nonneg (ih _) (mul_nonneg (by norm_num) (ih _))) (by norm_num)

theorem bin_small {n : ℕ → ℕ} {x : ℕ → ℝ} (h : Ahead atTop n (fun i => x i-speed*n i)) :
    Tendsto (fun i => bin (n i) (x i)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.bound spread)
  · exact Eventually.of_forall fun i => bin_nonneg _ _
  filter_upwards [h.pos] with i p
  apply (bin_far (sub_pos.mp p)).trans
  exact div_le_div_of_nonneg_right (by linarith [spread_pos]) (sq_nonneg _)

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {K z q : ℝ}

theorem height_top {y : ℕ → ℝ}
    (h : Tendsto (fun t => (y t-speed*t)/width t) atTop (𝓝 z)) :
    Tendsto y atTop atTop := by
  have a := (far_shift h 0).pos
  have b : Tendsto (fun t => speed*(longPart t:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp longPart_top).const_mul_atTop speed_pos
  apply tendsto_atTop_mono' _ _ b
  filter_upwards [a] with t p
  linarith

theorem early_limit (p : Front f g) {y : ℕ → ℝ}
    (h : Tendsto (fun t => (y t-speed*t)/width t) atTop (𝓝 z)) :
    Tendsto (fun t => f (longPart t) (y t)) atTop (𝓝 0) := by
  have a := far_shift h 0
  simp only [sub_zero] at a
  exact p.over a

theorem Front.surround (p : Front f g) (l : Tendsto g atTop (𝓝 K))
    (cl : BinomialLimit z q) {x : ℕ → ℝ}
    (h : Tendsto (fun t => (x t-speed*t)/width t) atTop (𝓝 z))
    {B lo hi : ℝ} (b : K < B) (bl : lo < K - (-B*q+B)) (bh : B*q < hi) :
    ∀ᶠ t in atTop, lo < f t (x t) ∧ f t (x t) < hi := by
  have pos : 0 ≤ K := ge_of_tendsto' l (fun y => (p.range 0 y).1.trans (p.le_limit 0 y))
  obtain ⟨a,ha⟩ := eventually_atTop.1 (l.eventually (gt_mem_nhds b))
  have upper := cl longPart _ longPart_top (centered_shift h margin_small)
  have neg : Tendsto (fun t => -margin t/width (longPart t)) atTop (𝓝 0) := by
    simpa only [neg_div,neg_zero] using margin_small.neg
  have lower := cl longPart _ longPart_top (centered_shift h (c:=fun t => -margin t) neg)
  have rem := bin_small (x:=fun t => x t - a) (far_shift h a)
  have err := margin_large.bound (4*spread+32)
  have u := (early_limit p h).add (((upper.const_mul B).add rem).add err)
  have d := (l.comp (height_top h)).sub
    (((lower.const_mul (-B)).add rem).add (err.const_add B))
  rw [zero_add,add_zero,add_zero] at u
  rw [add_zero,add_zero] at d
  filter_upwards [u.eventually (gt_mem_nhds bh), d.eventually (lt_mem_nhds bl),
      margin_large.pos, split_deadline] with t hu hd hm he
  have r (y : ℝ) (k : a ≤ y) : g y ≤ B := (ha y k).le
  have one := p.first hm (pos.trans b.le) r (longPart t) (shortPart t) (x t)
  have two := p.last hm (pos.trans b.le) r (longPart t) (shortPart t) (x t)
  rw [he] at one two
  dsimp only [Function.comp_apply] at hu hd
  rw [← sub_eq_add_neg] at hd
  have e : 0 ≤ (shortPart t:ℝ) := by positivity
  have o : spread * shortPart t / margin t ^ 2 ≤
      (4*spread+32) * ((shortPart t:ℝ)+1) / margin t ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith [spread_pos]) (sq_nonneg _)
  have w : (4*spread * shortPart t + 32) / margin t ^ 2 ≤
      (4*spread+32) * ((shortPart t:ℝ)+1) / margin t ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith [spread_pos]) (sq_nonneg _)
  constructor
  · linarith only [two, hd, w]
  · linarith only [one, hu, o]

theorem Front.transition (p : Front f g) (l : Tendsto g atTop (𝓝 K))
    (cl : BinomialLimit z q) {x : ℕ → ℝ}
    (h : Tendsto (fun t => (x t-speed*t)/width t) atTop (𝓝 z)) :
    Tendsto (fun t => f t (x t)) atTop (𝓝 (K*q)) := by
  have step (lo hi : ℝ) (a : lo<K*q) (b : K*q<hi) :
      ∀ᶠ t in atTop, lo<f t (x t) ∧ f t (x t)<hi := by
    have i : Tendsto (fun B : ℝ => B) (𝓝[>] K) (𝓝 K) := nhdsWithin_le_nhds
    have u := i.mul_const q
    have d := ((i.neg.mul_const q).add i).const_sub K
    rw [show K - (-K*q+K) = K*q by ring] at d
    have t : ∀ᶠ B in 𝓝[>] K, K < B := self_mem_nhdsWithin
    obtain ⟨B,k,m,n⟩ := (t.and
      ((d.eventually (lt_mem_nhds a)).and (u.eventually (gt_mem_nhds b)))).exists
    exact p.surround l cl h k m n
  apply tendsto_order.mpr
  constructor
  · exact fun lo a => (step lo (K*q+1) a (by linarith)).mono (fun _ v => v.1)
  exact fun hi b => (step (K*q-1) hi (by linarith) b).mono (fun _ v => v.2)

theorem profile_transition (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (cl : BinomialLimit z q) {x : ℕ → ℝ}
    (h : Tendsto (fun t => (x t-speed*t)/width t) atTop (𝓝 z)) :
    Tendsto (fun t => area t (x t)) atTop (𝓝 (K*q)) ∧
    Tendsto (fun t => roots t (x t)) atTop (𝓝 (K*q)) :=
  ⟨area_front.transition (l.comp tendsto_exp_atTop) cl h,
    roots_front.transition ((multiplier_limit l).comp tendsto_exp_atTop) cl h⟩

theorem midpoint (cl : BinomialLimit 0 (1/2)) :
    ∃ K : ℝ, 1/4000≤K ∧ K≤1 ∧ Tendsto (fun s => s*E s) atTop (𝓝 K) ∧
      Tendsto (fun t => area t (speed*t)) atTop (𝓝 (K/2)) ∧
      Tendsto (fun t => roots t (speed*t)) atTop (𝓝 (K/2)) := by
  obtain ⟨K,a,b,l,_⟩ := Tilt.positive_tails
  refine ⟨K,a,b,l,?_⟩
  have h := profile_transition l cl (x:=fun t => speed*t)
    (by simp only [sub_self,zero_div]; exact tendsto_const_nhds)
  rwa [show K*(1/2) = K/2 by ring] at h

end CollatzAnalysis.Visits
