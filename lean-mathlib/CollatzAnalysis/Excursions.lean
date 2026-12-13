import CollatzAnalysis.Density
import CollatzAnalysis.Heights

/-!
# Excursions at a density-one set of bit lengths

The finite counting proof gave us bit lengths and fall counts.
Here we read them on two scales. The gain for an individual start
is measured against x^κ. The gain for the fixed-time maximum is
measured against 3^k. These bounds are unconditional.
-/

namespace CollatzAnalysis

open Collatz Collatz.WordGrowth Collatz.Spacing

theorem kappa84 : 84/53 < kappa := by
  have h := lg_strict (x:=2^84) (y:=3^53) (by decide) (by decide +kernel)
  rw [lg_two_pow,lg_pow] at h
  push_cast at h
  unfold kappa
  linarith

theorem counted_lower {k x n s b : ℕ} (hx : 0<x)
    (e : falls (k+s*n) x=b*n) :
    (kappa-1)*k+lg x + (kappa*((s:ℝ)-b)-s)*n ≤ lg (walk (k+s*n) x) := by
  let t := k+s*n
  have count := split_count t x
  change falls t x = _ at e
  rw [e] at count
  have h : (oddCount (k+s*n) x:ℝ)+b*(n:ℝ)=k+s*(n:ℝ) := by exact_mod_cast count
  have m := lg_le (by positivity) (TwoSided.backward (k+s*n) x)
  rw [lg_mul (by positivity) hx,lg_mul (by positivity) (walk_pos hx _),lg_pow,lg_two_pow] at m
  push_cast at m
  unfold kappa
  linarith only [m,congrArg (fun z => z*lg 3) h]

/-- A numerical condition making the gain from the chosen counts larger than the
required power of the bit length. -/
def Sufficient (c b s d : ℕ) : Prop :=
  0<d ∧ (c:ℝ)*961 ≤ 960*d*(kappa*((s:ℝ)-b)-s)

/-- Take the logarithm of the bit length once more. -/
theorem offset_gain {k n c b s d : ℕ} (ok : Sufficient c b s d)
    (nk : k < 2^(c*(n+1))) (lo : 960≤n) (kp : 0<k) :
    (1/(d:ℝ))*lg k < (kappa*((s:ℝ)-b)-s)*n := by
  have upper := lg_strict kp nk
  rw [lg_two_pow] at upper
  push_cast at upper
  obtain ⟨dp,rate⟩ := ok
  have bound : 960 ≤ (n:ℝ) := by exact_mod_cast lo
  have h := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α:=ℝ) n)
  have a := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) c)
  rw [one_div,inv_mul_lt_iff₀ (by positivity : 0<(d:ℝ))]
  linarith only [a,upper,h]

theorem gain_at {k c x b s d n : ℕ} (ok : Sufficient c b s d)
    (lo : 960≤n) (kp : 2≤k) (nk : k < 2^(c*(n+1)))
    (band : bits k x) (e : falls (k+s*n) x=b*n) :
    (x:ℝ)^kappa*(lg x)^(1/(d:ℝ)) < walk (k+s*n) x ∧
      (3:ℝ)^k*(k:ℝ)^(1/(d:ℝ)) < 2*(M k (k+s*n):ℝ) := by
  have low : 2 ≤ x := (Nat.pow_le_pow_right (by decide : 0<2)
    (show 1≤k-1 by omega)).trans band.1
  have xp : 0<x := by omega
  have kl : 0<k := by omega
  have yp := walk_pos xp (k+s*n)
  have yp' := (maximum kl (k+s*n)).2 x band
  have mp := yp.trans_le yp'
  have a := counted_lower xp e
  have h := offset_gain ok nk lo kl
  have lx := lg_strict xp band.2
  rw [lg_two_pow] at lx
  have plus := mul_lt_mul_of_pos_left lx (show 0<kappa-1 by linarith [kappa84])
  have pl : 0<lg x := by linarith [lg_ge_one low]
  have pl' : Real.logb 2 (lg x) < lg k := Real.logb_lt_logb (by norm_num) pl lx
  constructor
  · rw [← Real.logb_lt_logb_iff (b:=2) (by norm_num) (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity),Real.logb_rpow_eq_mul_logb_of_pos pl]
    change kappa*lg x+(1/(d:ℝ))*Real.logb 2 (lg x)<lg (walk (k+s*n) x)
    have t := mul_le_mul_of_nonneg_left pl'.le (by positivity : 0≤1/(d:ℝ))
    linarith only [a,h,plus,t]
  · have lm := lg_le yp yp'
    have vlo := lg_le (Nat.two_pow_pos _) band.1
    rw [lg_two_pow,Nat.cast_sub (by omega),Nat.cast_one] at vlo
    rw [← Real.logb_lt_logb_iff (b:=2) (by norm_num) (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),Real.logb_pow,
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity),Real.logb_mul (by positivity) (by positivity),
      show Real.logb 2 2=1 by simp]
    change (k:ℝ)*kappa+1/(d:ℝ)*lg k < 1+lg (M k (k+s*n))
    linarith only [vlo,lm,a,h]

theorem exact_gain {k x n s b : ℕ} (band : bits k x) (e : falls (k+s*n) x=b*n) :
    (x:ℝ)^kappa*((3:ℝ)^s/(3^b*2^s))^n < walk (k+s*n) x := by
  have xp := (Nat.two_pow_pos _).trans_le band.1
  have yp := walk_pos xp (k+s*n)
  have lx := lg_strict xp band.2
  rw [lg_two_pow] at lx
  have plus := mul_lt_mul_of_pos_left lx (show 0<kappa-1 by linarith [kappa84])
  have h := counted_lower xp e
  rw [← Real.logb_lt_logb_iff (b:=2) (by norm_num) (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_pow,Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,Real.logb_pow,
    show Real.logb 2 2=1 by simp]
  change kappa*lg x+n*(s*kappa-(b*kappa+s*(1:ℝ))) < lg (walk (k+s*n) x)
  linarith only [plus,h]

/-- At length $k$ the fixed-time maximum exceeds the stated threshold and a large
set of starts realizes the specified counts and growth properties. -/
def Excursions (q c b s g d k : ℕ) : Prop :=
  let n := level c k
  let t := k+s*n
  (3:ℝ)^k*(k:ℝ)^(1/(d:ℝ)) < 2*(M k t:ℝ) ∧
  ∃ X : Finset ℕ, 2^(saving g n-9) ≤ X.card ∧
    ∀ x ∈ X, bits k x ∧ falls t x=b*n ∧ Paid q t x ∧
      (2≤q → Records t x) ∧ Padded.Least x t ∧
      (x:ℝ)^kappa*((3:ℝ)^s/(3^b*2^s))^n < walk t x ∧
      (x:ℝ)^kappa*(lg x)^(1/(d:ℝ)) < walk t x

theorem high_excursions {q c b s g d k : ℕ} (pos : 0<c) (ok : Sufficient c b s d)
    (bounds : 2*b≤s ∧ b≤c) (h : AtScale q c b s g k) : Excursions q c b s g d k := by
  let n := level c k
  obtain ⟨lo,X,count,all⟩ := h
  have kn : k ≠ 0 := by
    intro e
    rw [e,level] at lo
    simp at lo
  obtain ⟨a,bnd⟩ := (band_iff (n:=n) pos kn).mp rfl
  have np : 0<n := lt_of_lt_of_le (by decide) lo
  have big : 2 ≤ k :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤c*n from Nat.mul_pos pos np)).trans a
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_le count)
  obtain ⟨band,e,_,_⟩ := all x hx
  refine ⟨(gain_at ok lo big bnd band e).2,X,count,?_⟩
  intro y hy
  obtain ⟨by',ey,paid,rec',least⟩ := all y hy
  have fit : n ≤ c*n := by simpa using Nat.mul_le_mul_right n pos
  have room := (absorb_linear (lo.trans fit)).trans
    ((Nat.pow_le_pow_right (by decide : 0<2) (show c*n/48≤c*n by omega)).trans a)
  have bigY : 2^5≤y := (Nat.pow_le_pow_right (by decide : 0<2)
    (show 5≤k-1 by omega)).trans by'.1
  have one := Nat.mul_le_mul_right n bounds.1
  rw [mul_assoc] at one
  have two := Nat.mul_le_mul_right n bounds.2
  change (26<y → 3*(b*n)+c*n+2 ≤ k+s*n → 2*(b*n)≤s*n+3 → Padded.Least y (k+s*n)) at least
  exact ⟨by',ey,paid,rec',least (by omega) (by omega) (by omega),
    exact_gain by' ey,(gain_at ok lo big bnd by' ey).1⟩

theorem PowerSaving.mono {c g : ℕ} {p p' : ℕ → Prop} (h : PowerSaving c g p)
    (step : ∀ i, p i → p' i) : PowerSaving c g p' := by
  obtain ⟨A,X₀,bound⟩ := h
  refine ⟨A,X₀,?_⟩
  intro X hx
  exact (Nat.pow_le_pow_left (failures_le le_rfl (fun i _ => step i)) _).trans (bound X hx)

theorem abundance {q c b s g d : ℕ} (law : Periods q c b s g)
    (room : g+2≤c) (bounds : 2*b≤s ∧ b≤c) (ok : Sufficient c b s d) :
    Typical (Excursions q c b s g d) ∧ PowerSaving c g (Excursions q c b s g d) := by
  have step := fun k => high_excursions (q:=q) (g:=g) (k:=k) (by omega) ok bounds
  exact ⟨(law.typical room).mono step,(law.power room).mono step⟩

theorem previous_time :
    Typical (Excursions 4 20 1 3 2 120) ∧ PowerSaving 20 2 (Excursions 4 20 1 3 2 120) := by
  apply abundance same_time (by decide) (by decide)
  exact ⟨by decide,by push_cast; linarith only [kappa84]⟩

theorem abundant_four :
    Typical (Excursions 4 21 1 4 1 28) ∧ PowerSaving 21 1 (Excursions 4 21 1 4 1 28) := by
  apply abundance four_rises (by decide) (by decide)
  exact ⟨by decide,by push_cast; linarith only [kappa84]⟩

theorem abundant_records :
    Typical (Excursions 2 20 1 5 0 15) ∧ PowerSaving 20 0 (Excursions 2 20 1 5 0 15) := by
  apply abundance two_rises (by decide) (by decide)
  exact ⟨by decide,by push_cast; linarith only [kappa84]⟩

theorem abundant_any :
    Typical (Excursions 0 54 4 18 0 13) ∧ PowerSaving 54 0 (Excursions 0 54 4 18 0 13) := by
  apply abundance arbitrary_falls (by decide) (by decide)
  exact ⟨by decide,by push_cast; linarith only [kappa84]⟩

end CollatzAnalysis
