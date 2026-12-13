import Collatz.LandingBalance

/-!
# Two affine histories of unequal lengths with the same endpoint

## When two paths meet at different times

Suppose $T^s(p)=T^t(q)$ with $s<t$. If $3^{t+2}\mid4q+1$, then the shorter
source $p$ has weight strictly below $t$ (`LandingBalance.shorter_weight`). To
see the arithmetic obstruction, align the powers of two in the two affine
equations and compare the remaining constants modulo $3^{t+2}$
(`LandingBalance.unequal_clocks`).

Now let $x,p=L(x)$ be in $S$, put $y=L(p)$, assume $w(y)=1$ and take $s=g(p)$,
where $g$ is the landing delay. Retain the meeting and divisibility conditions
above, and suppose every input on both returns exceeds 32. Then
$2^{s+g(x)}y^5\le2^{4t}x^5$ (`LandingBalance.two_returns`). These are
hypotheses about particular paths.

**Open question** How could we force comparisons with these hypotheses along
an arbitrary trajectory avoiding 1?
-/

namespace Collatz.LandingBalance

private theorem reduce {a u n r : Nat} (dvd : n ∣ u) (small : r < n) :
    (a*u + r) % n = r := by
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_mul_left_of_dvd dvd a),
      Nat.zero_add, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small]

/-- At most one of two starts meeting after unequal numbers of steps can
have its shifted value divisible by the full power of three. -/
theorem unequal_clocks {t s h j B D p q y : Nat} (lt : s < t)
    (long : 2^t*y = 3^h*q+B) (short : 2^s*y = 3^j*p+D)
    (hq : 3^(t+2) ∣ 4*q+1) (hB : B ≤ 3^t) (hD : D ≤ 3^s)
    (hh : h ≤ t) (hj : j ≤ s) : ¬ 3^(t+2) ∣ 4*p+1 := by
  intro hp
  let c := 2^(t-s)
  have scale : ∀ z, z ≤ 3^s → c*z ≤ 3^t := by
    intro z hz
    calc
      _ ≤ 3^(t-s)*3^s := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hz
      _ = _ := by rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt lt)]
  have eq : 3^h*q+B = c*(3^j*p+D) := by
    rw [← long, ← short, ← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt lt)]
  have both : 3^h * (4*q+1) + (4*B + c*3^j) =
      (c*3^j) * (4*p+1) + (4*(c*D) + 3^h) := by
    calc
      _ = 4*(3^h*q+B) + 3^h + c*3^j := by
        simp only [Nat.mul_add, Nat.mul_one]
        ac_rfl
      _ = _ := by
        rw [eq]
        simp only [Nat.mul_add, Nat.mul_one]
        ac_rfl
  have bound : 3^(t+2) = 9*3^t := by rw [Nat.pow_add, Nat.mul_comm]
  have pos : 0 < 3^t := Nat.pow_pos (by decide)
  have left : 4*B + c*3^j < 3^(t+2) := by
    have := scale _ (Nat.pow_le_pow_right (by decide) hj)
    omega
  have right : 4*(c*D) + 3^h < 3^(t+2) := by
    have := scale D hD
    have := Nat.pow_le_pow_right (show 0 < 3 by decide) hh
    omega
  have same := congrArg (· % 3^(t+2)) both
  rw [reduce hq left, reduce hp right] at same
  have odd : 3^h % 2 = 1 := by rw [Nat.pow_mod, show 3%2 = 1 from rfl, Nat.one_pow]
  have even : c*3^j = 2*(2^(t-s-1)*3^j) := by
    unfold c
    rw [← Nat.mul_assoc, ← Nat.pow_succ', show (t-s-1).succ = t-s by omega]
  omega

private theorem coefficients (v t : Nat) :
    ∃ h B, 2^t * walk t v = 3^h*v+B ∧ B + 2^t ≤ 3^t ∧ h ≤ t := by
  induction t with
  | zero => exact ⟨0,0,by simp [walk,orbit],by decide,by decide⟩
  | succ t ih =>
    obtain ⟨h,B,eq,bound,le⟩ := ih
    rw [show walk (t+1) v = T (walk t v) from orbit_succ T t v, Nat.pow_succ,
        Nat.mul_assoc]
    by_cases even : walk t v % 2 = 0
    · have step : 2*T (walk t v) = walk t v := by rw [T,ite_eq_left even]; omega
      exact ⟨h,B,by rw [step,eq],by rw [Nat.pow_succ]; omega,by omega⟩
    · have step : 2*T (walk t v) = 3*walk t v+1 := by rw [T,ite_eq_right even]; omega
      refine ⟨h+1,3*B+2^t,?_,?_,by omega⟩
      · rw [step,Nat.mul_add,Nat.mul_left_comm (2^t),eq,Nat.mul_one,
          Nat.pow_succ',Nat.mul_assoc, Nat.mul_add]
        omega
      · rw [Nat.pow_succ]
        omega

theorem shorter_weight {s t p q : Nat} (lt : s < t)
    (meet : walk t q = walk s p) (deep : 3^(t+2) ∣ 4*q+1) : weight p < t := by
  obtain ⟨h,B,long,b,hb⟩ := coefficients q t
  obtain ⟨j,D,short,d,jd⟩ := coefficients p s
  rw [meet] at long
  have not_dvd := unequal_clocks lt long short deep
    (Nat.le_trans (Nat.le_add_right _ _) b) (Nat.le_trans (Nat.le_add_right _ _) d) hb jd
  rw [← threes_ge (by omega)] at not_dvd
  unfold weight
  omega

/-- Combining two first returns when the last starts at a shallower
ternary address than a rival reaching the same landing. -/
theorem two_returns {q p x t : Nat} (lt : gap p < t)
    (meet : walk t q = landing p) (deep : 3^(t+2) ∣ 4*q+1)
    (first : InS x) (middle : InS p) (join : landing x = p)
    (light : weight (landing p) = 1)
    (high : ∀ i, i < gap x → 32 < walk i x)
    (tall : ∀ i, i < gap p → 32 < walk i p) :
    2^(gap p+gap x)*(landing p)^5 ≤ 2^(4*t)*x^5 := by
  have bound := shorter_weight (p := p) lt meet deep
  have cost {v : Nat} (start : InS v) (hit : InS (landing v))
      (above : ∀ i, i < gap v → 32 < walk i v) :
      2^(gap v)*(landing v)^5 ≤ 2^(4*weight (landing v))*v^5 := by
    have k := time_power (t := gap v) start hit above
    rw [weights_gap (by unfold InS at start; omega)] at k
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) k
  have one := cost first (by rw [join]; exact middle) high
  rw [join] at one
  have two := cost middle ((weight_iff _).mp (by omega)) tall
  rw [light] at two
  calc
    _ = 2^(gap x)*(2^(gap p)*(landing p)^5) := by rw [Nat.add_comm,Nat.pow_add,Nat.mul_assoc]
    _ ≤ 2^(gap x)*(2^(4*1)*p^5) := Nat.mul_le_mul_left _ two
    _ = 2^(4*1)*(2^(gap x)*p^5) := by rw [Nat.mul_left_comm]
    _ ≤ 2^(4*1)*(2^(4*weight p)*x^5) := Nat.mul_le_mul_left _ one
    _ ≤ _ := by
      rw [← Nat.mul_assoc,← Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Collatz.LandingBalance
