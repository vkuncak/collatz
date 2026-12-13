import CollatzAnalysis.Scale

/-!
# Inverting many landings

The smallest source after j jumps is the minimum of one set of
integers. Repeating the operation "take the smallest immediate
source" is a different function. The section has a simple right
inverse, so both minima exist at every positive depth on the section.
We compare the logarithms of these two quantities.
-/

namespace CollatzAnalysis

open Collatz Collatz.CleanReturn Collatz.ShortestFork Collatz.VisitPieces

/-- For a section target $y$, take the infimum of the starts in the section that
reach $y$ in exactly $j$ landings. -/
noncomputable def best (j y : ℕ) : ℕ := sInf {x | InS x ∧ orbit landing j x = y}

/-- Starting from the target, choose a least one-step predecessor at each of $j$ stages. -/
noncomputable def greedy (j y : ℕ) : ℕ := orbit (best 1) j y

theorem predecessor {y : ℕ} (hy : InS y) (j : ℕ) :
    InS (2^(18*j)*y) ∧ orbit landing j (2^(18*j)*y) = y := by
  rw [pow_mul]
  exact ⟨landing_section_pow_mem hy j,by
    simpa using (landing_section_pow hy (Nat.le_refl j)).1⟩

theorem best_spec {y : ℕ} (hy : InS y) (j : ℕ) :
    InS (best j y) ∧ orbit landing j (best j y) = y := by
  exact Nat.sInf_mem (s:={x | InS x ∧ orbit landing j x = y}) ⟨_,predecessor hy j⟩

theorem best_le {x y j : ℕ} (hx : InS x) (p : orbit landing j x = y) : best j y ≤ x :=
  Nat.sInf_le (s:={v | InS v ∧ orbit landing j v = y}) ⟨hx,p⟩

theorem best_size {y : ℕ} (hy : InS y) (j : ℕ) :
    lg (best j y) ≤ 18*(j:ℝ)+lg y := by
  obtain ⟨mem,eq⟩ := predecessor hy j
  have h := lg_le (inS_pos (best_spec hy j).1) (best_le mem eq)
  rw [lg_mul (by positivity) (inS_pos hy),lg_two_pow] at h
  simpa using h

theorem greedy_size {y : ℕ} (hy : InS y) (j : ℕ) :
    InS (greedy j y) ∧ lg (greedy j y) ≤ 18*(j:ℝ)+lg y := by
  induction j generalizing y with
  | zero => simpa [greedy,orbit] using hy
  | succ j ih =>
    obtain ⟨m,b⟩ := ih (best_spec hy 1).1
    refine ⟨m,?_⟩
    change lg (greedy j (best 1 y)) ≤ _
    have h := best_size hy 1
    push_cast at h ⊢
    linarith

theorem least_exact {x y : ℕ} (p : Least x y) : best 1 y = x := by
  obtain ⟨mem,eq⟩ := best_spec p.2.1 1
  exact le_antisymm (best_le p.1 p.2.2.1) (p.2.2.2 _ mem eq)

theorem greedy_exact {x j : ℕ} (h : Greedy x j) : greedy j (orbit landing j x) = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := least_exact (h j (Nat.lt_succ_self _)).2
    change greedy j (best 1 (orbit landing (j+1) x)) = x
    rw [e]
    exact ih fun i hi => h i (by omega)

theorem short_bounds {x j : ℕ} (s : Short x j) :
    InS (orbit landing j x) ∧ x ≤ orbit landing j x ∧
    lg (orbit landing j x) ≤ lg x + j + 1 := by
  obtain ⟨mem,gr,steps⟩ := s
  obtain ⟨_,_,ge,last⟩ := PeakTail.shortest_tail (h:=j) mem (by
    have form := short_run_formula mem steps
    exact (show Nat.Coprime (8^j) (9^j) from
      ((show Nat.Coprime 8 9 by decide).pow_left _).pow_right _).dvd_of_dvd_mul_left
        ⟨_,form.symm⟩)
  have low := inS_large mem
  have cap : orbit landing j x ≤ 2^(j+1)*x := by
    have h := short_run_formula mem steps
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8^j)
    calc
      _ ≤ 8^j*(orbit landing j x + 7) := Nat.mul_le_mul_left _ (by omega)
      _ = 9^j*(x+7) := h
      _ ≤ (8*2)^j*(2*x) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by omega)
      _ = _ := by rw [mul_pow,pow_succ]; ring
  have a := lg_le (inS_pos last) cap
  rw [lg_mul (by positivity) (inS_pos mem),lg_two_pow] at a
  push_cast at a
  exact ⟨last,ge,by linarith⟩

/-- The exponent $1-1/\log_2 3$ governing how much more the greedy start can cost. -/
noncomputable def beta : ℝ := 1 - 1/kappa

theorem kappa_pos : 0 < kappa := by linarith [kappa_bounds.1]

theorem beta_mul : kappa*beta = kappa-1 := by
  unfold beta
  have := kappa_pos
  field_simp

theorem beta_bounds : 0 ≤ beta ∧ beta ≤ 1 := by
  have h := beta_mul
  constructor <;> apply le_of_mul_le_mul_left _ kappa_pos <;>
    linarith only [h,kappa_bounds.1]

theorem before_target {y : ℕ} (hy : InS y) (h : ℕ) :
    best 1 y ≤ orbit landing h (best (h+1) y) := by
  obtain ⟨mem,eq⟩ := best_spec hy (h+1)
  rw [orbit_succ] at eq
  have mid : InS (orbit landing h (best (h+1) y)) := by
    by_cases z : h = 0
    · subst h; exact mem
    rcases landing_stop (inS_pos mem) (Nat.pos_of_ne_zero z) with one|hit
    · rw [one,landing_one] at eq
      have := inS_large hy
      omega
    exact hit
  exact best_le mid eq

/-- Include the bounded exceptional endpoints as an additive constant.
This formulation is useful when the start is itself a minimum. -/
theorem uniform_log_bound (st : SubspaceAtTwo) (j : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℕ, 0 < x → lg (orbit landing j x) ≤ (kappa+ε)*lg x+C := by
  obtain ⟨B,bound⟩ := visits_refined st j ep
  refine ⟨max (lg (B+1)) (kappa+ε+6*allowance j),?_⟩
  intro x xp
  rw [landing_sample]
  have p := walk_pos xp (landingTime x j)
  have c := add_pos kappa_pos ep
  by_cases high : B < walk (landingTime x j) x+1
  · have h := (bound (landing_count xp j) high).2.2
    obtain ⟨v,a⟩ := penalties (landingTime x j) x
    have s := mul_le_mul_of_nonneg_left (lg_shift xp) c.le
    have shift := lg_le p (Nat.le_succ _)
    linarith only [h,v,a,s,shift,le_max_right (lg (B+1)) (kappa+ε+6*allowance j)]
  · have small := lg_le p (show walk (landingTime x j) x ≤ B+1 by omega)
    exact small.trans ((le_max_left _ _).trans
      (le_add_of_nonneg_left (mul_nonneg c.le (lg_nonneg xp))))

theorem inverse_compare {G U P Y A C ε : ℝ} (y0 : 0 ≤ Y) (e : 0 ≤ ε)
    (greed : G ≤ A+U) (opt : P ≤ A+Y) (last : U ≤ 18+Y)
    (bound : U ≤ (kappa+ε)*P+C) :
    G-P ≤ (beta+ε)*Y + (A+18+(ε*A+C)/kappa) := by
  have p := kappa_pos
  have b := mul_le_mul_of_nonneg_left last beta_bounds.1
  have add := mul_le_mul_of_nonneg_left opt e
  have eq : kappa*(beta*U) = (kappa-1)*U := by rw [← mul_assoc,beta_mul]
  have m : U-P ≤ beta*U + (ε*A+C)/kappa + ε*Y := by
    apply le_of_mul_le_mul_left _ p
    have k : kappa*((ε*A+C)/kappa) = ε*A+C := by field_simp
    have d := mul_le_mul_of_nonneg_right kappa_bounds.1 (show 0 ≤ ε*Y by positivity)
    linarith only [eq,bound,add,k,d]
  linarith only [b,m,greed,beta_bounds.2]

/-- The greedy error at each fixed positive depth has upper exponent
at most 1 - 1/kappa. The lower estimates distinguish depth two from
larger depths. -/
theorem greedy_upper (st : SubspaceAtTwo) (h : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, ∀ y : ℕ, N ≤ y → InS y →
      lg (greedy (h+1) y) - lg (best (h+1) y) ≤ (beta+ε)*lg y := by
  have half : 0 < ε/2 := by positivity
  obtain ⟨C,hc⟩ := uniform_log_bound st h half
  let A := 18*((h:ℝ)+1)
  obtain ⟨N,_,cost⟩ := absorb_constant (A+18+(ε/2*A+C)/kappa) half
  refine ⟨N,?_⟩
  intro y yn hy
  have p := inS_pos (best_spec hy (h+1)).1
  have u := (lg_le (inS_pos (best_spec hy 1).1) (before_target hy h)).trans (hc _ p)
  have g : lg (greedy (h+1) y) ≤ A+lg (best 1 y) := by
    change lg (greedy h (best 1 y)) ≤ _
    have := (greedy_size (best_spec hy 1).1 h).2
    unfold A
    linarith
  have b : lg (best (h+1) y) ≤ A+lg y := by simpa [A] using best_size hy (h+1)
  have l : lg (best 1 y) ≤ 18+lg y := by simpa using best_size hy 1
  have compare := inverse_compare (lg_nonneg (inS_pos hy)) half.le g b l u
  linarith only [compare,cost y yn]

/-!
## Keeping the logarithm of the logarithm

We have a gain in terms of the size of the competing source p.
To express it in terms of the target y, even a very crude power
bound on y in terms of p will suffice. We use the unconditional
quadratic bound per piece. This avoids any appeal to the Subspace
Theorem in the lower bounds.
-/

theorem coarse_growth {x z : ℕ} {w : List Piece} (ch : Chain x z w) :
    lg (z+1)+9 ≤ (2:ℝ)^w.length*(lg (x+1)+9) := by
  induction ch with
  | nil => simp
  | @cons x y z a w h tail ih =>
    have high : y+1 ≤ 2^9*(x+1)^2 :=
      (piece_growth h).trans (Nat.mul_le_mul_right _ (by decide))
    have first := lg_le (Nat.succ_pos _) high
    rw [lg_mul (by positivity) (by positivity),lg_two_pow,lg_pow] at first
    push_cast at first
    rw [List.length_cons,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem ll_transfer {p y j : ℕ} (hp : InS p) (hy : InS y) (eq : orbit landing j p = y) :
    ll y ≤ ll p + ((4*j+8 : ℕ) : ℝ) := by
  have pp := inS_pos hp
  obtain ⟨w,ch,len,_⟩ := bounded (landing_count pp j)
  rw [← landing_sample,eq] at ch
  have py := inS_pos hy
  have gp := lg_ge_one (show 2 ≤ p by have := inS_large hp; omega)
  have gy := lg_ge_one (show 2 ≤ y by have := inS_large hy; omega)
  have cap : lg y ≤ (2:ℝ)^(4*j+8)*lg p := by
    calc
      _ ≤ lg (y+1)+9 := by linarith [lg_le py (Nat.le_succ _)]
      _ ≤ (2:ℝ)^w.length*(lg (p+1)+9) := coarse_growth ch
      _ ≤ (2:ℝ)^(4*j+4)*(16*lg p) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) len) (by linarith [lg_shift pp])
          (by linarith [lg_nonneg (Nat.succ_pos p)]) (by positivity)
      _ = _ := by rw [show 4*j+8 = 4*j+4+4 by omega,pow_add (2:ℝ) (4*j+4), mul_assoc]; norm_num
  have pl : 0 < lg p := by linarith
  have yl : 0 < lg y := by linarith
  have h := (Real.logb_le_logb (b:=2) (by norm_num) yl (by positivity)).mpr cap
  rw [Real.logb_mul (by positivity) pl.ne',Real.logb_pow,show Real.logb 2 2 = 1 by simp,
    mul_one,add_comm] at h
  exact h

theorem inverse_lower {Y G P L C : ℝ} (data : kappa*P+(kappa-1)*L ≤ Y+C) :
    beta*(Y+L) ≤ G-P + (Y-G) + C/kappa := by
  have h := kappa_pos
  apply le_of_mul_le_mul_left _ h
  have a : kappa*(C/kappa) = C := by field_simp
  have b : kappa*(beta*(Y+L)) = (kappa-1)*(Y+L) := by rw [← mul_assoc,beta_mul]
  linarith only [data,a,b]

theorem large_start {N n r x : ℕ} (large : 2304*(N+7) ≤ n)
    (g : 3^(6*n+r) ≤ 2^r*(2304*(x+7))) : N ≤ x := by
  have one : n ≤ 3^(6*n) :=
    (Nat.lt_two_pow_self (n:=n)).le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have two : 2^r*n ≤ 3^(6*n+r) := by
    rw [add_comm,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) one
  have := Nat.le_of_mul_le_mul_left (two.trans g) (Nat.two_pow_pos _)
  omega

theorem pair_lower :
    ∃ C : ℝ, ∀ N : ℕ, ∃ y : ℕ, N ≤ y ∧ InS y ∧ Short (greedy 2 y) 2 ∧
      beta*lg y ≤ lg (greedy 2 y)-lg (best 2 y)+C := by
  refine ⟨3 + 23/kappa,?_⟩
  intro N
  obtain ⟨n,x,lo,_,short,eq,gain⟩ := pair (2304*(N+7))
  have g : 3^(6*n+0) ≤ 2^0*(2304*(x+7)) := by simpa using gain
  obtain ⟨mem,ge,up⟩ := short_bounds short
  refine ⟨orbit landing 2 x,(large_start lo g).trans ge,mem,?_,?_⟩
  · rwa [greedy_exact short.2.1]
  rw [greedy_exact short.2.1]
  have small := lg_le (inS_pos (best_spec mem 2).1) (best_le (peak_mem n) eq.symm)
  have comp := scale_bound short.1 g
  have high := lg_le (inS_pos short.1) ge
  have pk := mul_le_mul_of_nonneg_left small kappa_pos.le
  push_cast at up comp
  have good := inverse_lower (G:=lg x) (P:=lg (best 2 (orbit landing 2 x)))
    (Y:=lg (orbit landing 2 x)) (L:=0) (C:=23) (by linarith only [pk,comp,high])
  linarith only [up,good]

/-- At every fixed depth starting at three the pure power is too small.
Every step chosen by the greedy procedure is a shortest return. -/
theorem greedy_log_gain (h : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ y : ℕ, N ≤ y ∧ InS y ∧ Short (greedy (h+3) y) (h+3) ∧
      beta*(lg y+ll y) ≤ lg (greedy (h+3) y)-lg (best (h+3) y)+C := by
  let j := h+3
  let D := 17+3*h+2
  let H := ((D:ℝ)+27) + (kappa-1)*((4*j+8 : ℕ) : ℝ)
  refine ⟨(j:ℝ)+1+H/kappa,?_⟩
  intro N
  let r := 2304*(N+7)+5
  obtain ⟨n,x,lo,hi,short,eq,gain⟩ :=
    long_fork r h (2^(r+D)) (by unfold r; omega)
  have lower : 2304*(N+7) ≤ n :=
    le_trans (le_trans (show 2304*(N+7) ≤ r+D by unfold r; omega)
      Nat.lt_two_pow_self.le) lo
  have size : n < 2^(r+D+1) := by rw [pow_succ,mul_two]; exact hi
  obtain ⟨mem,ge,up⟩ := short_bounds short
  refine ⟨orbit landing (h+3) x,(large_start lower gain).trans ge,mem,?_,?_⟩
  · rwa [greedy_exact short.2.1]
  rw [greedy_exact short.2.1]
  have comp := log_gain short.1 gain size
  have small := lg_le (inS_pos (best_spec mem j).1) (best_le (peak_mem n) eq.symm)
  have high := lg_le (inS_pos short.1) ge
  have pk := mul_le_mul_of_nonneg_left small kappa_pos.le
  have paid := mul_le_mul_of_nonneg_left (ll_transfer (peak_mem n) mem eq.symm)
    (sub_nonneg.mpr kappa_bounds.1)
  have good := inverse_lower (G:=lg x) (P:=lg (best j (orbit landing j x)))
    (Y:=lg (orbit landing j x)) (L:=ll (orbit landing j x)) (C:=H)
    (by unfold H j; linarith only [pk,comp,high,paid])
  dsimp only [j] at *
  linarith only [up,good]

end CollatzAnalysis
