import Collatz.LiftCut
import CollatzAnalysis.GridSum

/-!
# A counting version of the balanced-word bound

The earlier bound on the minimum involves a geometric sum. We
will show that doubling the small inputs costs at most **one
additional term of size one per small odd input**, after dividing
through by the common factor $e^\lambda$. This gives a lower
bound on how many such odd inputs a cycle must have.

Here $p$ counts steps and $q$ counts odd inputs in one lap, with
$\gcd(p,q)=1$. The bound works for any initial rotation. The
only arithmetic input about the counts, apart from coprimality,
is the lower bound $1/D<p\log 2-q\log 3$.
-/

namespace CollatzAnalysis.Grid

open Finset Real Collatz Gelfond LiftCut

noncomputable def scaled (b : ℕ → ℕ) (x t : ℕ) :=
  3*(2:ℝ)^(t+b x)*walk t x/3^oddCount t x

theorem step (b : ℕ → ℕ) (x t : ℕ) :
    scaled b x (t+1) = scaled b x t +
      ((walk t x%2:ℕ):ℝ)*2^(t+b x)/3^oddCount t x := by
  have e : 2*(T (walk t x):ℝ) =
      (1+2*((walk t x%2:ℕ):ℝ))*walk t x+((walk t x%2:ℕ):ℝ) := by
    exact_mod_cast Anchor.step (walk t x)
  rw [scaled,scaled,oddCount_add,
      show oddCount 1 (walk t x)=walk t x%2 by simp [oddCount],
      show walk (t+1) x=T (walk t x) from orbit_succ T t x,
      show t+1+b x=t+b x+1 by omega,pow_succ,pow_add (3:ℝ)]
  rcases Nat.mod_two_eq_zero_or_one (walk t x) with h|h
  · rw [h] at e ⊢
    push_cast at e ⊢
    field_simp
    linarith only [e]
  · rw [h] at e ⊢
    push_cast at e ⊢
    field_simp
    linarith only [e]

theorem term_le {p q j : ℕ} (hq : 0<q) (pos : 0<Lam p q) (hj : j<q) :
    term p q j≤exp (Lam p q) := by
  have r : ratio q ≤ 1 := by
    rw [ratio,exp_le_one_iff]
    have l := log_pos (by norm_num : (1:ℝ)<2)
    exact neg_nonpos.mpr (by positivity)
  exact (point hq pos hj).trans (mul_le_of_le_one_right (exp_pos _).le
    (pow_le_one₀ (by unfold ratio; positivity) r))

theorem liftedTerm {b : ℕ → ℕ} {x p q t : ℕ} (a : LiftCut.Ahead b p q p x)
    (hq : 0<q) (pos : 0<Lam p q) (ht : t≤p) (hj : oddCount t x < q) :
    (2:ℝ)^(t+b x)/3^oddCount t x ≤
      term p q (oddCount t x) + exp (Lam p q)*(2^b (walk t x)-1) := by
  have l : (2:ℝ)^(t+b x) ≤ 2^(p*oddCount t x/q)*2^b (walk t x) := by
    exact_mod_cast position a hq ht
  have h : (2:ℝ)^(t+b x)/3^oddCount t x ≤
      term p q (oddCount t x) * 2^b (walk t x) := by
    rw [term,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right l (by positivity)
  have g := mul_le_mul_of_nonneg_right (term_le hq pos hj)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=b (walk t x))))
  linarith only [g,h]

theorem segment {b : ℕ → ℕ} {x p q t : ℕ} (a : LiftCut.Ahead b p q p x)
    (hq : 0<q) (pos : 0<Lam p q) (ht : t≤p) (hj : oddCount t x≤q) :
    scaled b x t ≤ scaled b x 0 + (∑ j ∈ range (oddCount t x), term p q j) +
      exp (Lam p q)*bill b t x := by
  induction t with
  | zero => simp [oddCount,bill,SlotCount.total]
  | succ t ih =>
    have j : oddCount (t+1) x = oddCount t x + walk t x%2 := by
      rw [oddCount_add]; simp [oddCount]
    have l : bill b (t+1) x = bill b t x + extra b (walk t x) := rfl
    rw [step,j,l,Nat.cast_add]
    rw [j] at hj
    have h := ih (by omega) (by omega)
    rcases Nat.mod_two_eq_zero_or_one (walk t x) with e|e
    · simpa [extra,e] using h
    · have f : (extra b (walk t x):ℝ) = 2^b (walk t x)-1 := by
        rw [extra,e,Nat.one_mul,Nat.cast_sub (by exact Nat.one_le_two_pow)]
        push_cast
        rfl
      rw [e,f,sum_range_succ,Nat.cast_one,one_mul]
      have v := liftedTerm a hq pos (t:=t) (by omega) (by omega)
      linarith only [h,v]

theorem full {b : ℕ → ℕ} {x p q : ℕ} (loop : walk p x=x)
    (o : oddCount p x=q) (a : LiftCut.Ahead b p q p x) (hq : 0<q)
    (pos : 0<Lam p q) :
    3*(exp (Lam p q)-1)*(2^b x*x) ≤
      (∑ j ∈ range q, term p q j) + exp (Lam p q)*bill b p x := by
  have h := segment a hq pos (le_refl p) o.le
  have s : scaled b x p = 3*exp (Lam p q)*(2^b x*x) := by
    rw [scaled,loop,o,pow_add,exp_lam]
    ring
  rw [s,o,show scaled b x 0 = 3*(2^b x*x) by simp [scaled,oddCount,walk,orbit,mul_assoc]] at h
  linarith only [h]

/-- Apply any verified upper bound on the sum for the original word. The starting point need not be the minimum.
Any natural number of shifts is allowed at each point. -/
theorem charge {x p q H : ℕ} {D C : ℝ} (loop : walk p x=x)
    (o : oddCount p x=q) (hq : 0<q)
    (pd : 0<D) (gap : 1/D<Lam p q) (cost : 2*(∑ j ∈ range q, term p q j)*log 2 ≤ exp (Lam p q)*C)
    (b : ℕ → ℕ)
    (high : ∀ i, H≤2^b (walk i x)*walk i x) :
    6*H*log 2 ≤ (D+1)*(C+2*bill b p x*log 2) := by
  obtain ⟨i,_,lap,same,a⟩ := LiftCut.rotate loop (show q*p=p*oddCount p x by
    rw [o,mul_comm]) b
  have pos : 0<Lam p q := lt_trans (by positivity) gap
  let R := exp (Lam p q)
  have lp : 0<log 2 := log_pos (by norm_num)
  have gt : 0 < R-1 := sub_pos.mpr (one_lt_exp_iff.mpr pos)
  have r : R ≤ (D+1)*(R-1) := by
    have l : 1/D<R-1 := by
      unfold R
      linarith only [gap,add_one_le_exp (Lam p q)]
    linarith only [(div_lt_iff₀ pd).mp l]
  have pay := full lap (same.trans o) a hq pos
  rw [bill_rotate loop] at pay
  have h : (H:ℝ) ≤ 2^b (walk i x)*walk i x := by exact_mod_cast high i
  have paid := (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num)
    (show 0≤R-1 from gt.le) : 0≤3*(R-1))).trans pay
  let S := ∑ j ∈ range q, term p q j
  have g : 2*S*log 2 ≤ R*C := cost
  have cpos : 0 ≤ C := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < R from exp_pos _)
    exact (show 0 ≤ 2*S*log 2 by unfold S term; positivity).trans g
  have extraCost : 0≤C+2*bill b p x*log 2 := by positivity
  apply le_of_mul_le_mul_left _ gt
  calc
    (R-1)*(6*H*log 2) = 2*(3*(R-1)*H)*log 2 := by ring
    _ ≤ 2*(S+R*bill b p x)*log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left paid (by norm_num)) lp.le
    _ ≤ R*(C+2*bill b p x*log 2) := by linarith only [g]
    _ ≤ (D+1)*(R-1)*(C+2*bill b p x*log 2) :=
      mul_le_mul_of_nonneg_right r extraCost
    _ = _ := by ring

/-- Weighted form. The starting point need not be the minimum.
Any natural number of shifts is allowed at each point. -/
theorem weight {x p q H : ℕ} {D : ℝ} (loop : walk p x=x)
    (o : oddCount p x=q) (cop : p.Coprime q) (hq : 0<q)
    (pd : 0<D) (gap : 1/D<Lam p q) (b : ℕ → ℕ)
    (high : ∀ i, H≤2^b (walk i x)*walk i x) :
    6*H*log 2 ≤ (D+1)*(q+log 2+2*bill b p x*log 2) := by
  exact charge loop o hq pd gap (one_block cop hq (lt_trans (by positivity) gap)) b high

/-!
## A lower bound on the number of small odd inputs

Let $B$ count the odd inputs below $H$, where every value on
the cycle is at least $H/2$. We obtain
$$
         B\ \ge\ \frac{3H}{D+1}-\frac{q}{2\log 2}-\frac12.
$$
Even if the count on the right is only a small fraction of $q$,
it can force many visits. Nothing is assumed about how the
parities are distributed around the cycle.
-/

theorem frequency {x p q H : ℕ} {D : ℝ} (loop : walk p x=x)
    (o : oddCount p x=q) (cop : p.Coprime q) (hq : 0<q)
    (pd : 0<D) (gap : 1/D<Lam p q)
    (floor : ∀ i, H≤2*walk i x) :
    3*H/(D+1)-q/(2*log 2)-1/2 ≤ (smallOdd H p x:ℝ) := by
  have h := weight loop o cop hq pd gap (liftAt H) (fun i => doubled (floor i))
  rw [bill_low] at h
  have lp : 0<log 2 := log_pos (by norm_num)
  field_simp
  linarith only [h]

end CollatzAnalysis.Grid
