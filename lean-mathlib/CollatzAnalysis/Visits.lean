import CollatzAnalysis.Columns
import Collatz.Threes

/-!
# Growth with a bounded number of visits

Let kappa be log base two of 3. For any fixed J and positive ε,
every sufficiently large positive starting value x satisfies

    T^t(x) ≤ x^(kappa + ε)

simultaneously for all t with at most J visits to the section at
times 1 through t. We keep an explicit penalty for steps spent
outside residue 26 and for factors of three in x+1.

The dependency on the Subspace Theorem is an explicit argument.
-/

namespace CollatzAnalysis

open Collatz Collatz.VisitPieces

/-- The base-two logarithm of a natural number, interpreted as a real number. -/
noncomputable def lg (x : ℕ) : ℝ := Real.logb 2 x

/-- The growth exponent $\log_2 3$ of a single long climb. -/
noncomputable def kappa := lg 3

theorem lg_two : lg 2 = 1 := by
  simp [lg]

theorem lg_nonneg {x : ℕ} (hx : 0 < x) : 0 ≤ lg x :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hx)

theorem lg_le {x y : ℕ} (hx : 0 < x) (xy : x ≤ y) : lg x ≤ lg y := by
  have hy := hx.trans_le xy
  exact (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr
    (by exact_mod_cast xy)

theorem lg_pow (x n : ℕ) : lg (x^n) = n * lg x := by
  simp [lg,Real.logb_pow]

theorem lg_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  simp only [lg,Nat.cast_mul]
  exact Real.logb_mul (by positivity) (by positivity)

theorem lg_floor {x : ℕ} (hx : 0 < x) : (x.log2 : ℝ) ≤ lg x := by
  have h := lg_le (by positivity) (Nat.log2_self_le hx.ne')
  rwa [lg_pow,lg_two,mul_one] at h

theorem kappa_bounds : 1 ≤ kappa ∧ kappa ≤ 5/3 := by
  have lo := lg_le (x:=2) (y:=3) (by decide) (by decide)
  have hi := lg_le (x:=3^3) (y:=2^5) (by decide) (by decide)
  rw [lg_two] at lo
  rw [lg_pow,lg_pow,lg_two] at hi
  norm_num at hi
  unfold kappa
  constructor <;> linarith

/-- Arithmetic after taking logarithms. First absorb the imprecision
2h/r into the cost of the ordinary steps. We obtain a uniform linear
time bound when the endpoint is large. A second use of the budget
then gives the sharp coefficient of both penalties. -/
theorem absorb {X Z A t h v d r ε : ℝ}
    (x0 : 0 ≤ X) (z0 : 0 ≤ Z) (d0 : 0 ≤ d) (v0 : 0 ≤ v)
    (h0 : 0 ≤ h) (ht : h ≤ t) (pre : 20 ≤ r)
    (eps : 0 < ε) (fine : 65 ≤ ε*r)
    (grade : 2*h ≤ t+A+3*d)
    (endpoint : t+Z ≤ 1+X+h*kappa)
    (budget : r*A ≤ r*(X-v*kappa+1+9*d) + (X+1+2*h)) :
    t ≤ 32*(X+(1+9*d)) ∧ A + v*kappa ≤ (1+ε)*X+5*(1+9*d) ∧
    Z + (kappa-1)*(v*kappa) + (1-kappa/2)*(t-A) ≤
      (kappa+ε)*X + 6*(1+9*d) := by
  obtain ⟨lo,hi⟩ := kappa_bounds
  have rp : 0 < r := by linarith
  have k0 : 0 ≤ kappa := by linarith
  have vk : 0 ≤ v*kappa := mul_nonneg v0 k0
  have coarse : 20*A ≤ 20*(X+1+9*d) + (X+1+2*h) := by
    by_cases small : A ≤ X+1+9*d
    · linarith
    · have rel := mul_le_mul_of_nonneg_right pre (sub_nonneg.mpr (le_of_not_ge small))
      linarith only [rel,budget,mul_nonneg rp.le vk]
  have cap : t ≤ 6+6*X+5*A+15*d := by
    linarith only [grade,endpoint,z0,mul_le_mul_of_nonneg_left hi h0]
  have time : t ≤ 32*(X+(1+9*d)) := by
    linarith only [cap,coarse,ht,x0,d0]
  have self : A + v*kappa ≤ (1+ε)*X+5*(1+9*d) := by
    apply le_of_mul_le_mul_left _ rp
    have ex := mul_le_mul_of_nonneg_right fine x0
    have err := mul_le_mul_of_nonneg_right pre (show 0 ≤ 1+9*d by linarith)
    linarith only [budget,ht,time,ex,err,d0]
  have ex0 := mul_nonneg eps.le x0
  refine ⟨time,self,?_⟩
  have g := mul_le_mul_of_nonneg_left grade k0
  have s := mul_le_mul_of_nonneg_left self (sub_nonneg.mpr lo)
  have slack := mul_le_mul_of_nonneg_right hi
    (show 0 ≤ ε*X+5*(1+9*d) by linarith)
  linarith only [g,s,slack,endpoint,ex0,d0,mul_le_mul_of_nonneg_right hi d0]

/-- A bound scaling with the maximum number $4J+4$ of pieces allowed by $J$ arrivals. -/
noncomputable def allowance (J : ℕ) : ℝ := 1 + 9 * (↑(4*J+4 : ℕ) : ℝ)

theorem allowance_pos (J : ℕ) : 0 < allowance J := by unfold allowance; positivity

/-- The uniform estimates, including the valuation penalty. Only the
endpoint has to clear the cutoff. Neither a time bound nor a lower
bound along the walk is assumed. -/
theorem visits_refined (st : SubspaceAtTwo) (J : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ B : ℕ, ∀ {x t : ℕ}, arrivals t x ≤ J → B < walk t x+1 →
      (t:ℝ) ≤ 32*(lg (x+1)+allowance J) ∧
      (selfSteps t x:ℝ) + threes (x+1)*kappa ≤
        (1+ε)*lg (x+1)+5*allowance J ∧
      lg (walk t x+1) + (kappa-1)*(threes (x+1)*kappa) +
        (1-kappa/2)*((t:ℝ)-selfSteps t x) ≤
        (kappa+ε)*lg (x+1)+6*allowance J := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 20 (65/ε))
  have coarse : (20:ℝ) ≤ r := (le_max_left _ _).trans hr.le
  have fine : (65:ℝ) ≤ ε*r := by
    rw [mul_comm]
    exact (div_le_iff₀ ep).mp ((le_max_right _ _).trans hr.le)
  let d := 4*J+4
  obtain ⟨B,budget⟩ := chain_budget st d r (by exact_mod_cast (show (0:ℝ) < r by linarith))
  refine ⟨B,?_⟩
  intro x t marks high
  obtain ⟨w,ch,len,time,odds,steps⟩ := bounded marks
  let v := threes (x+1)
  obtain ⟨u,hu⟩ := (threes_ge (Nat.succ_pos x) (d:=v)).mp (le_refl v)
  have fac : x+1 = u*3^v := hu.trans (mul_comm _ _)
  have up : 0 < u := Nat.pos_of_ne_zero (by intro e; simp [e] at fac)
  obtain ⟨paid,prod⟩ := budget ch len high fac
  obtain ⟨_,ht,grade⟩ := ch.counts
  rw [steps,odds] at paid
  rw [time,odds] at prod
  rw [time,odds] at ht
  rw [steps,time,odds] at grade
  have size : 2 * oddCount t x ≤ t + selfSteps t x + 3*d := by omega
  have endlog := lg_le (by positivity) prod
  rw [lg_mul (by positivity) (by positivity),lg_pow,
      lg_mul (by positivity) (by positivity),lg_mul (by positivity) (by positivity),
      lg_pow,lg_two,mul_one,← add_assoc] at endlog
  have sum : lg u = lg (x+1) - v*kappa := by
    rw [fac,lg_mul up (by positivity),lg_pow]
    unfold kappa
    ring
  have realpaid : (r:ℝ)*selfSteps t x ≤
      r*((u.log2:ℝ)+1+9*d) + (((x+1).log2:ℝ)+1+2*oddCount t x) := by
    exact_mod_cast paid
  apply absorb (h:=(oddCount t x:ℝ)) (lg_nonneg (Nat.succ_pos _))
    (lg_nonneg (Nat.succ_pos _)) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ht) coarse ep fine (by exact_mod_cast size) endlog
  have fu := lg_floor up
  rw [sum] at fu
  have fu' := mul_le_mul_of_nonneg_left fu (Nat.cast_nonneg (α:=ℝ) r)
  change (r:ℝ)*selfSteps t x ≤ r*(lg (x+1)-v*kappa+1+9*d) + _
  linarith only [realpaid,fu',lg_floor (Nat.succ_pos x)]

/-- A fixed additive error is eventually smaller than an arbitrary
positive multiple of the logarithm. -/
theorem absorb_constant (C : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : ℕ, N ≤ x → C ≤ ε*lg x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  refine ⟨2^n,by positivity,?_⟩
  intro x hx
  have h := lg_le (by positivity) hx
  rw [lg_pow,lg_two,mul_one] at h
  rw [mul_comm]
  exact (div_le_iff₀ ep).mp (hn.le.trans h)

theorem lg_power_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (p : ℝ) :
    lg y ≤ p*lg x ↔ (y:ℝ) ≤ (x:ℝ)^p := by
  have p1 : 0 < (x:ℝ) := by positivity
  have p2 : 0 < (y:ℝ) := by positivity
  rw [← Real.logb_le_logb (b:=2) (by norm_num) p2 (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos p1]
  rfl

theorem lg_shift {x : ℕ} (hp : 0 < x) : lg (x+1) ≤ 1 + lg x := by
  have h := lg_le (Nat.succ_pos x) (show x+1 ≤ 2*x by omega)
  rwa [lg_mul (by decide) hp,lg_two] at h

theorem penalties (t x : ℕ) :
    0 ≤ (kappa-1)*(threes (x+1)*kappa) ∧
    0 ≤ (1-kappa/2)*((t:ℝ)-selfSteps t x) := by
  obtain ⟨w,ch,_,time,_,steps⟩ := pieces t x
  have h := ch.counts.1
  rw [steps,time] at h
  obtain ⟨lo,hi⟩ := kappa_bounds
  exact ⟨mul_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith)),
    mul_nonneg (by linarith) (sub_nonneg.mpr (by exact_mod_cast h))⟩

/-- A uniform power bound at arbitrary stopping times. -/
theorem bounded_visits (st : SubspaceAtTwo) (J : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : ℕ, N ≤ x → ∀ t : ℕ, arrivals t x ≤ J →
      (walk t x:ℝ) ≤ (x:ℝ)^(kappa+ε) := by
  have half : 0 < ε/2 := by positivity
  obtain ⟨B,bound⟩ := visits_refined st J half
  obtain ⟨N,np,small⟩ := absorb_constant (kappa+ε/2+6*allowance J) half
  refine ⟨max B N,lt_of_lt_of_le np (le_max_right _ _),?_⟩
  intro x hx t vis
  have np' := (le_max_right _ _).trans hx
  have xp := np.trans_le np'
  have yp := walk_pos xp t
  apply (lg_power_iff xp yp _).mp
  by_cases high : B < walk t x+1
  · have h := (bound vis high).2.2
    obtain ⟨v,a⟩ := penalties t x
    have s := mul_le_mul_of_nonneg_left (lg_shift xp)
      (show 0 ≤ kappa+ε/2 by linarith [kappa_bounds.1])
    have shift := lg_le yp (Nat.le_succ _)
    linarith only [h,v,a,s,shift,small x np']
  · have less : walk t x ≤ x := by omega
    exact (lg_le yp less).trans (le_mul_of_one_le_left (lg_nonneg xp)
      (by linarith [kappa_bounds.1]))

/-- A first return can take an input-dependent amount of time. The
only budget needed here is the number of returns. -/
theorem fixed_landings (st : SubspaceAtTwo) (j : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : ℕ, N ≤ x →
      (orbit landing j x:ℝ) ≤ (x:ℝ)^(kappa+ε) := by
  obtain ⟨N,p,h⟩ := bounded_visits st j ep
  refine ⟨N,p,?_⟩
  intro x hx
  rw [landing_sample]
  exact h x hx _ (landing_count (p.trans_le hx) j)

/-- Contrapositive for any proposed family of large gains. -/
theorem many_visits (st : SubspaceAtTwo) (J : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → ∀ t : ℕ,
      (x:ℝ)^(kappa+ε) < (walk t x:ℝ) → J < arrivals t x := by
  obtain ⟨N,_,h⟩ := bounded_visits st J ep
  exact ⟨N,fun x hx t gain => lt_of_not_ge fun few => gain.not_ge (h x hx t few)⟩

end CollatzAnalysis
