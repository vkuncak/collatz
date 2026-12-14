import Collatz.AnchorSharp
import CollatzAnalysis.Gelfond.Basic

/-!
# A sharp logarithmic correction between successive visits

The elementary comparison in `Collatz.Anchor.cut` gives an
input $w$ before any self-step at residue 26. The logarithmic
correction on this part of the path is less than $2/(w-1)$.
For a lower bound $m$ on the inputs before any self-step,
$2/(m-1)$ is therefore enough. No smaller coefficient works
even on actual first returns with arbitrarily large minima.

The logarithmic correction adds under concatenation. This is
the reason to study it on a cycle. When the path closes, the
logarithms of the endpoints cancel, leaving $P\ln 2-O\ln 3$.
-/

namespace CollatzAnalysis.Lap

open Collatz VisitPieces Gelfond

noncomputable def charge (t x : ℕ) :=
  Lam t (oddCount t x) + Real.log (walk t x) - Real.log x

theorem charge_add (t u x : ℕ) :
    charge (t+u) x=charge t x+charge u (walk t x) := by
  have e : walk (t+u) x=walk u (walk t x) := orbit_add T _ _ _
  unfold charge Lam
  rw [e,oddCount_add]
  push_cast
  ring

theorem closed {x p : ℕ} (loop : walk p x=x) :
    charge p x=Lam p (oddCount p x) := by simp [charge,loop]

theorem log_eq {t x : ℕ} (hx : 0<x) :
    charge t x=Real.log ((2^t*(walk t x:ℝ))/(3^oddCount t x*x)) := by
  have y := walk_pos hx t
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  unfold charge Lam
  ring

theorem lower {t x : ℕ} (hx : 0<x) :
    (((2^t*walk t x-3^oddCount t x*x:ℕ):ℝ)) ≤
      ((2^t*walk t x:ℕ):ℝ)*charge t x := by
  have y := walk_pos hx t
  rw [Nat.cast_sub (TwoSided.backward t x), log_eq hx]
  push_cast
  have a := Real.log_le_sub_one_of_pos
    (by positivity : (0:ℝ)<(3^oddCount t x*x:ℝ)/(2^t*walk t x))
  rw [← inv_div,Real.log_inv,inv_div] at a
  have b := mul_le_mul_of_nonneg_left a
    (by positivity : (0:ℝ)≤2^t*walk t x)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity),mul_one] at b
  linarith

theorem upper_of_point {t x w : ℕ} (hx : 0<x) (hw : 1<w)
    (pay : 2^t*walk t x*(w-1)<3^oddCount t x*x*(w+1)) :
    charge t x < 2/((w:ℝ)-1) := by
  have y := walk_pos hx t
  have pos : (0:ℝ)<(w:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hw)
  have u : ((2^t*walk t x*(w-1):ℕ):ℝ)<((3^oddCount t x*x*(w+1):ℕ):ℝ) :=
    by exact_mod_cast pay
  rw [Nat.cast_mul,Nat.cast_sub hw.le] at u
  push_cast at u
  rw [log_eq hx]
  apply lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by positivity))
  rw [div_sub_one (by positivity),div_lt_div_iff₀ (by positivity) pos]
  linarith only [u]

/-- The cut is on this trajectory at or before the start of
the climb. This positional information is used in the cycle proof. -/
theorem cut {t x : ℕ} (unit : x%3≠0) (ht : 0<t) (clearPath : arrivals (t-1) x=0)
    (big : ∀ i, i<t → 1<walk i x) :
    ∃ i, i<t ∧ selfSteps i x=0 ∧ charge t x < 2/((walk i x:ℝ)-1) := by
  obtain ⟨i,lt,c,pay⟩ := Anchor.cut unit ht clearPath
  exact ⟨i,lt,c,upper_of_point (by omega) (big i lt) pay⟩

theorem upper {t x m : ℕ} (unit : x%3≠0) (ht : 0<t)
    (clearPath : arrivals (t-1) x=0) (pm : 1<m)
    (low : ∀ i, i<t → selfSteps i x=0 → m≤walk i x) :
    charge t x < 2/((m:ℝ)-1) := by
  obtain ⟨i,lt,c,pay⟩ := Anchor.cut unit ht clearPath
  have le := low i lt c
  have mpos : (0:ℝ)<(m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast pm)
  exact (upper_of_point (by omega) (pm.trans_le le) pay).trans_le
    (div_le_div_of_nonneg_left (by norm_num) mpos (sub_le_sub_right (by exact_mod_cast le) _))

/-- The correction in logarithmic units is no smaller than
the fraction supplied by the additive term. -/
theorem sample_lower {n x m y : ℕ} (s : Anchor.Sample n x m y) :
    2*((4:ℝ)^n-3^n) ≤ 4^n*((m+1:ℝ)*charge (4*n+7) x) := by
  have mem := s.start
  unfold InS at mem
  have ly := lower (t:=4*n+7) (x:=x) (by omega)
  rw [s.span.last,s.span.rises] at ly
  have a := s.lower
  have b : (((2*(4^n-3^n)*(2^(4*n+7)*y)):ℕ):ℝ) ≤
      (((4^n*((m+1)*(2^(4*n+7)*y-3^(3*n+4)*x))):ℕ):ℝ) := by exact_mod_cast a
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left (by decide : 3≤4) n)] at b
  rw [Nat.cast_mul (4^n),Nat.cast_mul (m+1),Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at b
  have v : 0<((2^(4*n+7)*y:ℕ):ℝ) := by
    have h := s.stop
    unfold InS at h
    have p : 0<y := by omega
    positivity
  apply le_of_mul_le_mul_right _ v
  refine b.trans ?_
  have w := mul_le_mul_of_nonneg_left ly (by positivity : 0≤(4:ℝ)^n*((m:ℝ)+1))
  linarith only [w]

theorem sample_charge {n x m y : ℕ} (s : Anchor.Sample n x m y) :
    (n:ℝ)*(2-((m:ℝ)-1)*charge (4*n+7) x) ≤ 10 := by
  have size := s.big
  have high : 1<m := by
    have := Nat.pow_pos (n:=n) (by decide : 0<3)
    omega
  have mem := s.start
  unfold InS at mem
  have up := upper (x:=x) (t:=4*n+7) (by omega) (by omega) s.first high
    (fun i le _ => s.span.low i (by omega))
  have h := sample_lower s
  have a := Anchor.decays n
  have d : ((n:ℝ)+3)*3^n≤3*4^n := by exact_mod_cast a
  have short : (n:ℝ)*(2-((m:ℝ)+1)*charge (4*n+7) x) ≤ 6 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<4^n)
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n),d,
      (by positivity : (0:ℝ)<3^n)]
  have nm : (n:ℝ)≤(m:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    have v := Nat.lt_two_pow_self (n:=n)
    have w := Nat.pow_le_pow_left (by decide : 2≤3) n
    exact_mod_cast (show n+1≤m by omega)
  have pm : (0:ℝ)<(m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast high)
  have g := mul_le_mul_of_nonneg_left up.le (Nat.cast_nonneg (α:=ℝ) n)
  have z : (n:ℝ)*charge (4*n+7) x ≤ 2 := by
    refine g.trans ?_
    rw [← mul_div_assoc,div_le_iff₀ pm]
    linarith
  linarith only [short,z]

/-- No real coefficient less than two works, even for paths
with a prescribed lower bound on every one of their entries. -/
theorem sharp {c : ℝ} (lt : c<2) (N : ℕ) :
    ∃ x t m, InS x ∧ 0<t ∧ InS (walk t x) ∧ arrivals (t-1) x=0 ∧
      N<m ∧ (∀ i, i≤t → m≤walk i x) ∧
      c < ((m:ℝ)-1)*charge t x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (10/(2-c)) (N:ℝ))
  have h := (max_lt_iff.mp hn).1
  have a : N<n := by exact_mod_cast (max_lt_iff.mp hn).2
  obtain ⟨x,m,y,s⟩ := Anchor.samples (show 0<n by omega)
  have big : N<m := by
    have v := Nat.lt_two_pow_self (n:=n)
    have w := Nat.pow_le_pow_left (by decide : 2≤3) n
    have u := s.big
    omega
  refine ⟨x,4*n+7,m,s.start,by omega,by rw [s.span.last]; exact s.stop,
    s.first,big,s.span.low,?_⟩
  rw [div_lt_iff₀ (by linarith : 0<2-c)] at h
  exact lt_of_mul_lt_mul_left (by linarith only [h,sample_charge s]) (Nat.cast_nonneg (α:=ℝ) n)

end CollatzAnalysis.Lap
