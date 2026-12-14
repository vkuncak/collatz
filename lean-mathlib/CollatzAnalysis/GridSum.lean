import CollatzAnalysis.CyclePair
import Collatz.GridCut

/-!
# Estimating the balanced numerator without writing the word

Write $p/q$ in lowest terms and let $\lambda=p\log2-q\log3>0$.
The positions in the upper-bound word are $\lfloor pj/q\rfloor$.
After dividing out the powers of three, the contribution at one
such position is
$$
  2^{\lfloor pj/q\rfloor}/3^j
     = e^{j\lambda/q} 2^{-(pj\bmod q)/q}.
$$
For $0\le j<q$ the first factor lies between 1 and $e^\lambda$.
The second factor runs through a geometric progression in a
different order. This lets us work even with tens of billions
of positions.
-/

namespace CollatzAnalysis.Grid

open Finset Real Collatz Gelfond

theorem permute {p q : ℕ} (cop : p.Coprime q) (hq : 0<q) (f : ℕ → ℝ) :
    (∑ j ∈ range q, f (p*j%q)) = ∑ j ∈ range q, f j := by
  let r (j : ℕ) := p*j%q
  have inj : Set.InjOn r ↑(range q) := by
    intro i hi j hj eq
    exact (Nat.ModEq.cancel_left_of_coprime (c:=p) cop.symm eq).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have same : (range q).image r=range q := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr inj).ge
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ hq)
  exact (sum_image (f:=f) inj).symm.trans (congrArg (fun s => ∑ j ∈ s, f j) same)

noncomputable def ratio (q : ℕ) := exp (-(log 2/q))

/-- The first omitted term is exactly one half. Bounding the
denominator of the geometric sum gives an error of at most a
half in the total, however large the denominator $q$ is. -/
theorem geometric {q : ℕ} (hq : 0<q) :
    2*(∑ j ∈ range q, ratio q ^ j)*log 2 ≤ (q:ℝ) + log 2 := by
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have half : ratio q ^ q = 1/2 := by
    rw [ratio,← exp_natCast_mul,mul_neg,mul_div_cancel₀ _ qp.ne',exp_neg,exp_log (by norm_num)]
    norm_num
  have h := add_one_le_exp (log 2/q)
  have l : (log 2/q+1)*ratio q ≤ 1 := by
    rw [ratio,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    exact h
  have a : log 2 ≤ (q+log 2)*(1-ratio q) := by
    have eq : q*(log 2/q+1)=q+log 2 := by
      rw [mul_add,mul_div_cancel₀ _ qp.ne',mul_one,add_comm]
    have k := mul_le_mul_of_nonneg_left l qp.le
    rw [← mul_assoc,eq] at k
    linarith only [k]
  let S := ∑ j ∈ range q, ratio q ^ j
  have nn : 0 ≤ S := by unfold S ratio; positivity
  have g : S*(1-ratio q)=1-1/2 := by rw [← half]; exact geom_sum_mul_neg _ _
  calc
    _ ≤ 2*S*((q+log 2)*(1-ratio q)) := mul_le_mul_of_nonneg_left a (by positivity)
    _ = 2*(q+log 2)*(S*(1-ratio q)) := by ring
    _ = _ := by rw [g]; ring

noncomputable def term (p q j : ℕ) := (2:ℝ)^(p*j/q)/3^j

theorem point {p q j : ℕ} (hq : 0<q) (pos : 0<Lam p q) (hj : j<q) :
    term p q j ≤ exp (Lam p q) * ratio q ^ (p*j%q) := by
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have split : ((p*j%q:ℕ):ℝ) + q*((p*j/q:ℕ):ℝ) = p*j := by
    exact_mod_cast Nat.mod_add_div (p*j) q
  have e : term p q j = exp (j/q*Lam p q) * ratio q ^ (p*j%q) := by
    rw [term,ratio,← exp_natCast_mul,← exp_add]
    have eq : (j:ℝ)/q*Lam p q+((p*j%q:ℕ):ℝ)*-(log 2/q) =
        ((p*j/q:ℕ):ℝ)*log 2-j*log 3 := by
      unfold Lam
      field_simp
      linear_combination -log 2 * split
    rw [eq,exp_sub,exp_natCast_mul,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2),
      exp_log (by norm_num : (0:ℝ)<3)]
  rw [e]
  have h : (j:ℝ)/q ≤ 1 := (div_le_one qp).mpr (by exact_mod_cast hj.le)
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_of_le_one_left pos.le h))
    (by unfold ratio; positivity)

theorem one_block {p q : ℕ} (cop : p.Coprime q) (hq : 0<q) (pos : 0<Lam p q) :
    2*(∑ j ∈ range q, term p q j)*log 2 ≤ exp (Lam p q)*(q+log 2) := by
  have h := sum_le_sum (s:=range q) fun j h => point hq pos (mem_range.mp h)
  rw [← mul_sum,permute cop hq (fun r => ratio q ^ r)] at h
  have ln := log_pos (show (1:ℝ)<2 by norm_num)
  calc
    _ ≤ 2*(exp (Lam p q)*(∑ j ∈ range q, ratio q ^ j))*log 2 :=
      mul_le_mul_of_nonneg_right (by gcongr) ln.le
    _ = exp (Lam p q)*(2*(∑ j ∈ range q, ratio q ^ j)*log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geometric hq) (exp_pos _).le

theorem numerator (p q n : ℕ) :
    3*(GridCut.upper p q n:ℝ) / 3^n = ∑ j ∈ range n, term p q j := by
  induction n with
  | zero => simp [GridCut.upper]
  | succ n ih =>
    rw [sum_range_succ,← ih,GridCut.upper,term]
    push_cast
    rw [pow_succ]
    field_simp

theorem exp_lam (p q : ℕ) : exp (Lam p q)=(2:ℝ)^p/3^q := by
  rw [Lam,exp_sub,exp_natCast_mul,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2),
    exp_log (by norm_num : (0:ℝ)<3)]

/-- Each further copy is scaled by exactly $2^p/3^q$. The same
factor appears in the closing equation, so it will cancel. -/
theorem shift {p q : ℕ} (hq : 0<q) (d j : ℕ) :
    term p q (q*d+j) = exp (Lam p q)^d * term p q j := by
  have e : p*(q*d+j)/q=p*d+p*j/q := by
    rw [Nat.mul_add, Nat.mul_left_comm p q d, Nat.mul_add_div hq]
  rw [term,term,e,pow_add,pow_add,exp_lam,div_pow,← pow_mul,← pow_mul,div_mul_div_comm]

theorem repeats {p q : ℕ} (hq : 0<q) (d : ℕ) :
    (∑ j ∈ range (q*d), term p q j) =
      (∑ i ∈ range d, exp (Lam p q)^i) * (∑ j ∈ range q, term p q j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,add_mul]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => shift (p:=p) hq d j)

open FloorRank

theorem close {x p q d : ℕ} (c : MinCycle x (p*d)) (o : oddCount (p*d) x=q*d)
    (hq : 0<q) : 3*(exp (Lam p q)-1)*x ≤ (∑ j ∈ range q, term p q j) := by
  have hd : 0<d := Nat.pos_of_mul_pos_left c.pos
  have cut := GridCut.ceiling c hq (show q*(p*d)=p*oddCount (p*d) x by rw [o,Nat.mul_left_comm])
  have lt := (CyclePair.positive c).1
  rw [o] at cut lt
  have nat : (2^(p*d):ℕ)*x ≤ 3^(q*d)*x+GridCut.upper p q (q*d) := by
    rw [Nat.sub_mul] at cut
    omega
  have er : (2:ℝ)^(p*d)*x ≤ 3^(q*d)*x+(GridCut.upper p q (q*d):ℝ) := by exact_mod_cast nat
  have norm : 3*(exp (Lam p q)^d-1)*x ≤ ∑ j ∈ range (q*d), term p q j := by
    rw [← numerator,exp_lam,div_pow,← pow_mul,← pow_mul]
    field_simp
    linarith only [er]
  let S := ∑ i ∈ range d, exp (Lam p q)^i
  have sp : 0<S := sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr hd.ne')
  rw [repeats hq,← geom_sum_mul] at norm
  apply le_of_mul_le_mul_left _ sp
  rw [show S*(3*(exp (Lam p q)-1)*x)=3*(S*(exp (Lam p q)-1))*x by ring]
  exact norm

/-!
The result has a particularly convenient form when a rational
lower bound $1/D$ on $\lambda$ is available. If $x$ is the
minimum of the cycle then
$$
             6x\log 2\le (D+1)(q+\log 2).
$$
The number of copies of $p,q$ drops out. To see why, add the
corrections for all the copies. Both that sum and the difference
of powers in the closing equation contain the geometric sum
$1+e^\lambda+\dots+e^{(d-1)\lambda}$.
-/

theorem price {x p q d : ℕ} {D : ℝ} (c : MinCycle x (p*d))
    (o : oddCount (p*d) x=q*d) (cop : p.Coprime q) (hq : 0<q)
    (pd : 0<D) (gap : 1/D<Lam p q) :
    6*x*log 2 ≤ (D+1)*(q+log 2) := by
  have pos : 0<Lam p q := lt_trans (by positivity) gap
  let R := exp (Lam p q)
  have lp : 0<log 2 := log_pos (by norm_num)
  have gt : 0 < R-1 := sub_pos.mpr (one_lt_exp_iff.mpr pos)
  have a : R ≤ (D+1)*(R-1) := by
    have l : 1/D<R-1 := by
      unfold R
      linarith only [gap,add_one_le_exp (Lam p q)]
    linarith only [(div_lt_iff₀ pd).mp l]
  have b := close c o hq
  apply le_of_mul_le_mul_left _ gt
  calc
    (R-1)*(6*x*log 2) = 2*(3*(R-1)*x)*log 2 := by ring
    _ ≤ 2*(∑ j ∈ range q, term p q j)*log 2 := by gcongr
    _ ≤ R*(q+log 2) := one_block cop hq pos
    _ ≤ (D+1)*(R-1)*(q+log 2) := mul_le_mul_of_nonneg_right a (by positivity)
    _ = (R-1)*((D+1)*(q+log 2)) := by ring

end CollatzAnalysis.Grid
