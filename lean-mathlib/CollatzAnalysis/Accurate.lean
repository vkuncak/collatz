import CollatzAnalysis.Suffix
import CollatzAnalysis.Rhin
import Collatz.PeakRecords

/-!
# Certified ranges for reading order from the parity word

The elementary theorem `WordComparison.accurate` accepts a power
gap certificate, with no hypothesis on stopping times. Here we give

* a concrete range at $2^{71}$, reusing an existing pair of Farey
  neighbors from the cycle analysis,
* a family with no upper bound on the size and an explicit range,
* an exponentially growing range in the bit length, conditional
  on the external two-logarithm estimate `RhinTwo`.

The floor is a lower bound on the outputs of falls. For a new
band record this follows from the definition of the band itself.
-/

namespace CollatzAnalysis.Comparison

open Collatz Collatz.LastSource Collatz.WordComparison

theorem at_71 : Accurate (2^71) 114208327603 :=
  accurate Suffix.bounded (by decide) (by decide)

theorem block_71 {k n : ℕ} (large : 71 ≤ k) (le : n < 114208327604) (a : ℕ) :
    runningMax k (a+n) = max (runningMax k a) (blockMax k a n) :=
  at_71.extend (by omega) (Nat.pow_le_pow_right (by decide) large) (by omega) a

theorem growing {u : ℕ} (large : 341 ≤ u) : Accurate (2^(2*u)) (u*2^79) := by
  have t := Suffix.half_bits large
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have s : 2^(2*u)=2^u*2^u := by rw [← pow_add,two_mul]
  apply accurate (N:=2^(2*u)) (Suffix.long_gap large (Nat.le_refl (u*2^79)))
  · rw [s]
    exact (Nat.mul_le_mul t (show 201 ≤ 2^u by omega)).trans (by omega)
  rw [s]
  have high := Nat.mul_le_mul (Nat.mul_le_mul_left 3 t) (show 2^u+1 ≤ 2*2^u by omega)
  apply high.trans
  rw [Nat.mul_mul_mul_comm]
  omega

theorem rhin_gap (rh : RhinTwo) {L : ℕ} (large : 2 ≤ L) :
    GapThrough L (L^14+1) := by
  intro t b _ le cnt lt
  have d : 0 < 2^t-3^b := by omega
  have p : 3^b ≤ L^14*(2^t-3^b) := by
    by_cases hi : 2 ≤ b
    · exact (log_gap rh hi cnt lt).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))
    have small : 3^b ≤ 3^1 := Nat.pow_le_pow_right (by decide) (by omega)
    have big := Nat.pow_le_pow_left large 14
    exact small.trans ((by omega : 3^1 ≤ L^14).trans (Nat.le_mul_of_pos_right _ d))
  rw [Nat.add_mul,one_mul]
  omega

theorem rhin (rh : RhinTwo) {L N : ℕ} (large : 2 ≤ L) (cost : L^15 ≤ 4*(N+1)) :
    Accurate N L := by
  have big := Nat.pow_le_pow_left large 14
  have room : 402*L ≤ L^15 := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (by omega)
  apply accurate (N:=N) (rhin_gap rh large) (by omega)
  have b : 3*(L^14+1+1) ≤ 4*L^14 := by omega
  rw [Nat.mul_right_comm]
  have p := Nat.mul_le_mul_right L b
  rw [Nat.mul_assoc 4,← pow_succ] at p
  change _ ≤ 4*L^15 at p
  omega

/-!
## Infinitely many square-root scales, without a logarithm hypothesis

Choose a very large integer $C$. Consider the first denominator
$q$ where a positive relative gap $2^q/3^b-1$ is at most $1/C$.
Any earlier positive gap has a larger logarithm. Let
$\Lambda(t,h)=t\log 2-h\log 3$. For $0<t<q$ and $\Lambda(t,h)>0$
we have
$$
 q\Lambda(t,h)=t\Lambda(q,b)+(tb-qh)\log 3.
$$
The determinant $tb-qh$ must be positive since $q>t$ and
$\Lambda(t,h)>\Lambda(q,b)$. It is an integer, so
$\Lambda(t,h)>(\log 3)/q>1/q$. One especially close approach
certifies **all the earlier comparisons**. The argument even
handles the case in which the threshold is never crossed.
-/

open Gelfond Real

/-- A positive relative power gap no larger than $1/C$. -/
def Close (C q : ℕ) : Prop :=
  ∃ b, b ≤ q ∧ 3^b < 2^q ∧ C*(2^q-3^b) ≤ 3^b

theorem determinant {q t h b : ℕ} (pos : 0 < t) (lt : t < q)
    (p : 0 < Lam q b) (s : Lam q b < Lam t h) :
    1/(q:ℝ) < Lam t h := by
  have tp : (0:ℝ) < t := by positivity
  have qp : (0:ℝ) < q := by exact_mod_cast pos.trans lt
  have tl : (t:ℝ) < q := by exact_mod_cast lt
  have log3 : 1 < log 3 := by
    rw [← exp_lt_exp,exp_log (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have l : (t:ℝ)*Lam q b < q*Lam t h :=
    (mul_lt_mul_of_pos_left s tp).trans (mul_lt_mul_of_pos_right tl (p.trans s))
  have sign : q*h < t*b := by
    by_contra! bad
    have r : (t:ℝ)*b ≤ q*h := by exact_mod_cast bad
    unfold Lam at l
    linarith only [l,mul_le_mul_of_nonneg_right r (show 0 ≤ log 3 by linarith)]
  have one : (q:ℝ)*h+1 ≤ t*b := by exact_mod_cast Nat.succ_le_of_lt sign
  rw [div_lt_iff₀ qp]
  have u := mul_pos tp p
  unfold Lam at u ⊢
  linarith only [log3,u,mul_le_mul_of_nonneg_right one (show 0 ≤ log 3 by linarith)]

theorem lam_log (t h : ℕ) :
    Lam t h = log ((2:ℝ)^t/3^h) := by
  rw [log_div (by positivity) (by positivity),log_pow,log_pow]
  rfl

theorem before_close {C q : ℕ} (pc : 0 < C) (near : Close C q)
    (first : ∀ t, t < q → ¬Close C t) : GapThrough (q-1) q := by
  obtain ⟨b,bq,big,cost⟩ := near
  intro t h tp limit ht gap
  have qt : t < q := by omega
  have precise : 3^h < C*(2^t-3^h) :=
    Nat.lt_of_not_ge (fun e => first t qt ⟨h,ht,gap,e⟩)
  have a : C*2^q ≤ (C+1)*3^b := by
    rw [Nat.mul_sub] at cost; rw [Nat.add_mul,one_mul]; omega
  have d : (C+1)*3^h < C*2^t := by
    have pp : 0 < 3^h := by positivity
    rw [Nat.mul_sub] at precise; rw [Nat.add_mul,one_mul]; omega
  refine Suffix.from_log (by omega) gap (fun _ => determinant (b:=b) tp qt ?_ ?_)
  · rw [lam_log]
    exact log_pos ((one_lt_div (by positivity)).mpr (by exact_mod_cast big))
  rw [lam_log,lam_log]
  apply log_lt_log (by positivity)
  refine lt_of_le_of_lt (b:=((C:ℝ)+1)/C) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (C:ℝ)]
    exact_mod_cast a
  rw [div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ (C:ℝ)]
  exact_mod_cast d

theorem arbitrarily_good (B : ℕ) : ∃ L, B ≤ L ∧ GapThrough L (L+1) := by
  classical
  let C := 3^B+1
  have pc : 0 < C := Nat.succ_pos _
  by_cases yes : ∃ q, Close C q
  · let q := Nat.find yes
    have near : Close C q := Nat.find_spec yes
    have first : ∀ t, t < q → ¬Close C t := fun _ h => Nat.find_min yes h
    have g := before_close pc near first
    obtain ⟨b,bq,big,cost⟩ := near
    have gt : B < q := by
      apply Nat.lt_of_not_ge
      intro low
      have a := Nat.pow_le_pow_right (by decide : 0 < 3) (bq.trans low)
      have s := Nat.le_mul_of_pos_right C (show 0 < 2^q-3^b by omega)
      unfold C at cost s
      omega
    exact ⟨q-1,by omega,by rwa [show q-1+1=q by omega]⟩
  let L := B+C
  refine ⟨L,Nat.le_add_right _ _,?_⟩
  intro t h _ _ ht lt
  apply Nat.lt_of_not_ge
  intro no
  have hle := Nat.mul_le_mul_right (2^t-3^h) (show C ≤ L+1 by unfold L; omega)
  exact yes ⟨t,h,ht,lt,hle.trans no⟩

/-- A block of length $\sqrt N$ with floor $N$, at arbitrarily large even bit lengths. -/
theorem square_root (B : ℕ) :
    ∃ m, B ≤ m ∧ Accurate (2^(2*m)) (2^m) := by
  obtain ⟨L,le,gap⟩ := arbitrarily_good (2^(max B 8))
  have p : 0 < L := lt_of_lt_of_le (Nat.two_pow_pos _) le
  let m := L.log2
  have big : max B 8 ≤ m := (Nat.le_log2 p.ne').mpr le
  have upper : L < 2^m*2 := by rw [← pow_succ]; exact Nat.lt_log2_self
  have low : 2^m ≤ L := Nat.log2_self_le p.ne'
  have g : GapThrough (2^m) (L+1) :=
    fun t b ht bound cnt lt => gap t b ht (bound.trans low) cnt lt
  have a : 256 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0<2) (show 8 ≤ m by omega)
  have s : 2^(2*m) = 2^m * 2^m := by rw [two_mul,pow_add]
  have c : 2^m*201 ≤ 2*(2^(2*m)+1) := by
    rw [s]
    exact (Nat.mul_le_mul_left (2^m) (show 201 ≤ 2^m by omega)).trans (by omega)
  have f : 3*2^m*(L+1+1) ≤ 16*(2^(2*m)+1) := by
    rw [s]
    have h := Nat.mul_le_mul_left (3*2^m) (show L+1+1 ≤ 3*2^m by omega)
    rw [Nat.mul_mul_mul_comm] at h
    omega
  exact ⟨m,by omega,accurate g c f⟩

end CollatzAnalysis.Comparison
