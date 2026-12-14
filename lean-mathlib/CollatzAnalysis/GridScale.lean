import CollatzAnalysis.LiftEstimate

/-!
# Counting at larger heights and with repeated ratios

There are two separate integers here. The step and odd counts
are $dp,dq$, with $p/q$ reduced. This says nothing about whether
the cycle repeats. The threshold $H$ may be up to $2^k$ times
the minimum. To reach this height, raise every input below it
by a factor $2^k$. Only odd inputs cost anything.

The factor $d$ matters because we see each residue modulo $q$
$d$ times. The proof handles the common factor symbolically,
without enumeration of a single residue.
-/

namespace CollatzAnalysis.Grid

open Finset Real Collatz Gelfond LiftCut

theorem lambda_mul (p q d : ℕ) : Lam (p*d) (q*d)=d*Lam p q := by
  simp only [Lam,Nat.cast_mul]
  ring

theorem block_count {p q d : ℕ} (cop : p.Coprime q) (hq : 0<q) (hd : 0<d)
    (pos : 0<Lam p q) :
    2*(∑ j ∈ range (q*d), term (p*d) (q*d) j)*log 2 ≤
      exp (Lam (p*d) (q*d))*(d*(q+log 2)) := by
  have same (j : ℕ) : term (p*d) (q*d) j=term p q j := by
    rw [term,term,Nat.mul_comm p d,Nat.mul_comm q d,Nat.mul_assoc,
        Nat.mul_div_mul_left _ _ hd]
  let R := exp (Lam p q)
  let S := ∑ i ∈ range d, R^i
  have hi : S*R ≤ d*R^d := by
    unfold S
    rw [sum_mul]
    have g : 1≤R := (one_lt_exp_iff.mpr pos).le
    calc
      _ ≤ ∑ _i ∈ range d, R^d := by
        refine sum_le_sum fun i hi => ?_
        rw [← pow_succ]
        exact pow_le_pow_right₀ g (mem_range.mp hi)
      _ = _ := by simp
  have l := log_pos (by norm_num : (1:ℝ)<2)
  have s : 0≤S := by unfold S R; positivity
  simp_rw [same]
  rw [repeats hq,lambda_mul,exp_natCast_mul]
  calc
    _ = S*(2*(∑ j ∈ range q, term p q j)*log 2) := by unfold S R; ring
    _ ≤ S*(R*(q+log 2)) := mul_le_mul_of_nonneg_left (one_block cop hq pos) s
    _ = S*R*(q+log 2) := by ring
    _ ≤ d*R^d*(q+log 2) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by unfold R; ring

/-- A bound with no hypothesis that a lap is primitive. -/
theorem billed {x p q d H : ℕ} {D : ℝ} (loop : walk (p*d) x=x)
    (o : oddCount (p*d) x=q*d) (cop : p.Coprime q) (hq : 0<q)
    (hd : 0<d) (pd : 0<D) (gap : 1/D<Lam p q)
    (b : ℕ → ℕ) (high : ∀ i, H≤2^b (walk i x)*walk i x) :
    d*(3*H/(D+d)-q/(2*log 2)-1/2) ≤ (bill b (p*d) x:ℝ) := by
  have pos : 0<Lam p q := lt_trans (by positivity) gap
  have f : 1/(D/d)<Lam (p*d) (q*d) := by
    rw [lambda_mul,div_div_eq_mul_div]
    rw [one_mul]
    simpa only [← mul_div_assoc,mul_one] using
      mul_lt_mul_of_pos_left gap (show (0:ℝ)<d by positivity)
  have h := charge loop o (Nat.mul_pos hq hd) (by positivity) f
    (block_count cop hq hd pos) b high
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  field_simp at h ⊢
  linarith only [h]

theorem distribution {x p q d H k : ℕ} {D : ℝ} (loop : walk (p*d) x=x)
    (o : oddCount (p*d) x=q*d) (cop : p.Coprime q) (hq : 0<q)
    (hd : 0<d) (pd : 0<D) (gap : 1/D<Lam p q)
    (floor : ∀ i, H≤2^k*walk i x) :
    d*(3*H/(D+d)-q/(2*log 2)-1/2) ≤ ((2:ℝ)^k-1)*smallOdd H (p*d) x := by
  have v := billed loop o cop hq hd pd gap (raiseAt H k) (fun i => raised (floor i))
  rw [bill_raised,Nat.cast_mul,Nat.cast_sub Nat.one_le_two_pow] at v
  push_cast at v
  exact v

end CollatzAnalysis.Grid
