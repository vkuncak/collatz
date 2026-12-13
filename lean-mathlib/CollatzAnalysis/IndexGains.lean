import CollatzAnalysis.Returning

/-!
# A lower bound for the iterated landing map in index coordinates

Since x = 27i+20, dividing the endpoint by 27 leaves some slack
in the power comparison. In particular the original gain survives
with a factor of two to spare. The proof keeps the precise quotient
as well as the shortcut time.
-/

namespace CollatzAnalysis

open Finset Collatz Collatz.WordGrowth Collatz.CleanReturn

theorem scale27 : (128:ℝ) ≤ 27^kappa := by
  have h : lg (2^7) ≤ kappa*lg 27 := by
    rw [lg_two_pow,lg_27]
    push_cast
    nlinarith [kappa84]
  exact_mod_cast (lg_power_iff (by decide : 0<27) (by decide : 0<2^7) kappa).mp h

theorem index_gain {x t n : ℕ} (h : Chain x t n) (p : 0<n) {A : ℝ}
    (nonneg : 0≤A) (gain : (x:ℝ)^kappa*A < walk t x) :
    2*((x/27 : ℕ):ℝ)^kappa*A < orbit indexStep n (x/27) := by
  let i := x/27
  let j := orbit indexStep n i
  have xeq : 27*i+20 = x := point_index h.1
  have yeq : 27*j+20 = walk t x := (index_chain h).1
  have gt := h.increasing p le_rfl
  rw [landing_sample x n,h.2.1] at gt
  change x<walk t x at gt
  have jp : 1 ≤ j := by omega
  have high : (walk t x:ℝ) ≤ 47*(j:ℝ) := by
    exact_mod_cast (show walk t x ≤ 47*j by omega)
  have jpos : 0<(j:ℝ) := by positivity
  have cap : (27:ℝ)*i≤x := by exact_mod_cast (show 27*i≤x by omega)
  have pow := Real.rpow_le_rpow (by positivity) cap
    (show 0≤kappa by linarith [kappa84])
  rw [Real.mul_rpow (by norm_num) (by positivity)] at pow
  have lower := (mul_le_mul_of_nonneg_right scale27
    (show 0≤(i:ℝ)^kappa by positivity)).trans pow
  have both := (mul_le_mul_of_nonneg_right lower nonneg).trans_lt (gain.trans_le high)
  change 2*(i:ℝ)^kappa*A < (j:ℝ)
  linarith only [both,jpos]

/-- The same witness yields growth estimates for the section values and for the
corresponding indices. -/
def Gains (q k n s d x : ℕ) : Prop :=
  let t := k+s*n
  let i := x/27
  let y := orbit landing n x
  let j := orbit indexStep n i
  Returning q k t n x ∧
  (x:ℝ)^kappa*((3:ℝ)^s/(3^1*2^s))^n < y ∧
  (x:ℝ)^kappa*(lg x)^(1/(d:ℝ)) < y ∧
  2*(i:ℝ)^kappa*((3:ℝ)^s/(3^1*2^s))^n < j ∧
  2*(i:ℝ)^kappa*(lg i)^(1/(d:ℝ)) < j

theorem to_gains {q c k s n d x : ℕ} (ok : Sufficient c 1 s d)
    (lo : 960 ≤ n) (kp : 2≤k) (nk : k < 2^(c*(n+1)))
    (h : Returning q k (k+s*n) n x) : Gains q k n s d x := by
  have ⟨band,ib,_,chain,_,_⟩ := h
  have num : falls (k+s*n) x=1*n := by omega
  have a := exact_gain band num
  have b := (gain_at ok lo kp nk band num).1
  have ep := landing_sample x n
  rw [chain.2.1] at ep
  have ih := (Nat.two_pow_pos _).trans_le ib.1
  have ihi : x/27 ≤ x := by omega
  have lp := lg_nonneg ih
  have plus := lg_le ih ihi
  have compare := Real.rpow_le_rpow lp plus (by positivity : 0≤1/(d:ℝ))
  have base := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) x) kappa
  have t := (mul_le_mul_of_nonneg_left compare base).trans_lt b
  exact ⟨h,ep.symm ▸ a,ep.symm ▸ b,index_gain chain (by omega) (by positivity) a,
    index_gain chain (by omega) (by positivity) t⟩

/-- Many starts at the chosen scale achieve the stated growth, with distinct final
values and distinct final indices. -/
def LandingGains (q c s g d k : ℕ) : Prop :=
  let n := level c k
  960 ≤ n ∧ ∃ X : Finset ℕ, 2^(saving g n-19) ≤ X.card ∧
    (∀ x ∈ X, Gains q k n s d x) ∧
    Set.InjOn (orbit landing n) X ∧
    Set.InjOn (fun x : ℕ => x/27) X ∧
    Set.InjOn (fun x : ℕ => orbit indexStep n (x/27)) X

theorem lift_returns {q c s g d k : ℕ} (pos : 0<c)
    (ok : Sufficient c 1 s d) (h : ReturnScale q c s g k) :
    LandingGains q c s g d k := by
  let n := level c k
  obtain ⟨lo,X,num,all⟩ := h
  have kn : k ≠ 0 := by
    intro e
    rw [e,level] at lo
    simp at lo
  obtain ⟨a,bnd⟩ := (band_iff (n:=n) pos kn).mp rfl
  have np : 0<n := lt_of_lt_of_le (by decide) lo
  have big : 2 ≤ k :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤c*n from Nat.mul_pos pos np)).trans a
  have path (x : ℕ) (mem : x ∈ X) : Chain x (k+s*n) n := (all x mem).2.2.2.1
  refine ⟨lo,X,num,fun x hx => to_gains ok lo big bnd (all x hx),?_,?_,?_⟩
  · intro x hx y hy eq
    rw [landing_sample,landing_sample,(path x hx).2.1,(path y hy).2.1] at eq
    exact no_merger (path x hx) (path y hy) eq
  · intro x hx y hy eq
    exact (point_index (path x hx).1).symm.trans
      ((congrArg point eq).trans (point_index (path y hy).1))
  · intro x hx y hy eq
    apply no_merger (path x hx) (path y hy)
    rw [← (index_chain (path x hx)).1,← (index_chain (path y hy)).1]
    exact congrArg point eq

theorem large_landings :
    Typical (LandingGains 2 20 5 0 15) ∧ PowerSaving 20 0 (LandingGains 2 20 5 0 15) := by
  have ok : Sufficient 20 1 5 15 := ⟨by decide,by push_cast; linarith only [kappa84]⟩
  have step := fun k => lift_returns (q:=2) (g:=0) (k:=k) (by decide) ok
  exact ⟨(return_records.typical (by decide)).mono step,(return_records.power (by decide)).mono step⟩

theorem many_landings :
    Typical (LandingGains 4 20 3 2 120) ∧ PowerSaving 20 2 (LandingGains 4 20 3 2 120) := by
  have ok : Sufficient 20 1 3 120 := ⟨by decide,by push_cast; linarith only [kappa84]⟩
  have step := fun k => lift_returns (q:=4) (g:=2) (k:=k) (by decide) ok
  exact ⟨(return_many.typical (by decide)).mono step,(return_many.power (by decide)).mono step⟩

/-- Translating bit lengths lets us count directly in the index
coordinate. The number of exceptions below X is bounded by the
old number below X+a. -/
theorem shift_count (p : ℕ → Prop) (a X : ℕ) :
    (failures (fun i => p (i+a)) 0 X).card ≤ (failures p 0 (X+a)).card := by
  apply card_le_card_of_injOn (fun i => i+a)
  · intro i hi
    obtain ⟨_,l,f⟩ := fail_iff.mp hi
    exact fail_iff.mpr ⟨Nat.zero_le _,Nat.add_lt_add_right l a,f⟩
  · intro i _ j _ eq
    exact Nat.add_right_cancel eq

theorem Typical.shift {p : ℕ → Prop} (h : Typical p) (a : ℕ) :
    Typical (fun i => p (i+a)) := by
  intro R
  obtain ⟨K,ok⟩ := h (2*R)
  refine ⟨K+a,?_⟩
  intro X lo
  refine (Nat.mul_le_mul_left R (shift_count p a X)).trans ?_
  have h := ok (X+a) (by omega)
  rw [mul_assoc] at h
  omega

theorem PowerSaving.shift {p : ℕ → Prop} {c g : ℕ}
    (h : PowerSaving c g p) (a : ℕ) : PowerSaving c g (fun i => p (i+a)) := by
  obtain ⟨A,K,ok⟩ := h
  let d := 16*c-(16*g+1)
  refine ⟨A*2^d,K+a,?_⟩
  intro X lo
  have bound := (Nat.pow_le_pow_left (shift_count p a X) (16*c)).trans
    (ok (X+a) (by omega))
  refine bound.trans ?_
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)

theorem large_indices :
    Typical (fun K => LandingGains 2 20 5 0 15 (K+5)) ∧
    PowerSaving 20 0 (fun K => LandingGains 2 20 5 0 15 (K+5)) :=
  ⟨large_landings.1.shift 5,large_landings.2.shift 5⟩

/-- A direct formulation using only the initial index, its bit
length K, the index map and real powers. -/
theorem index_records :
    Typical fun K =>
      let n := (K+5).log2 / 20
      ∃ I : Finset ℕ, 2^(n/16-19) ≤ I.card ∧ Set.InjOn (orbit indexStep n) I ∧
        ∀ i ∈ I, bits K i ∧ 2*(i:ℝ)^kappa*(lg i)^(1/(15:ℝ)) < orbit indexStep n i ∧
          ∀ a<n, let j := orbit indexStep a i
                 j < indexStep j ∧ ∀ u, indexStep u = indexStep j → j≤u := by
  apply large_indices.1.mono
  intro K h
  obtain ⟨_,X,num,all,_,ij,outputs⟩ := h
  let f := fun x : ℕ => x/27
  refine ⟨X.image f,?_,?_,?_⟩
  · rw [card_image_of_injOn ij]
    simpa only [saving,zero_mul,zero_add,level] using num
  · intro i hi j hj eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact congrArg f (outputs hx hy eq)
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨r,_,_,_,gain⟩ := all x hx
    exact ⟨by simpa only [Nat.add_sub_cancel] using r.2.1,gain,
      (index_chain r.2.2.2.1).2⟩

end CollatzAnalysis
