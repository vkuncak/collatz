import Collatz.Threes
import Collatz.JumpGrowth
import Collatz.Index

/-!
# A valuation identity for returns to 20 modulo 27

## Where the capacities come from

For a positive integer $u$, write $\nu_3(u)$ for the number of factors of
three in $u$ (`threes`). Give each arrival at $y$ weight
$w(y)=\max(0,\nu_3(4y+1)-2)$ (`LandingBalance.weight`). This is positive
exactly on $S$. Indeed $4(27k+20)+1=27(4k+3)$, so a section point has weight
$1+\nu_3(4k+3)$.

Each step also contributes a nonnegative loss at its **input**
(`LandingBalance.loss`). A third quantity, the reserve
(`LandingBalance.reserve`), carries forward the factors still present. The
one-step equation (`LandingBalance.balance_step`) adds twice the odd-input
indicator, the incoming reserve and the loss. This equals one plus the arrival
weight and the outgoing reserve.

For a segment between section points with $t$ arrows and $h$ odd inputs, the
two endpoint reserves are both 1. Summing cancels all reserves
(`LandingBalance.section_balance`) and gives

$$
2h+\text{total loss}=t+\text{total arrival weight}.
$$

## Exercise 11.1

**Statement.** Compute the weight at 182. Use the six arrows from 47
to find the total loss on this first return.

<details class="proof" markdown="1">
<summary>Solution</summary>

Here $4\cdot182+1=729=3^6$, so the weight is 4. There is no intermediate
visit to the section. Five inputs are odd, giving $10+\text{loss}=6+4$.
The total loss is zero.

</details>
-/

namespace Collatz.LandingBalance

/-- Count factors of 3 in $4x+1$ beyond the first two. This is positive precisely
at a section value. -/
def weight (x : Nat) := threes (4*x+1) - 2

/-- The part of the ternary valuation carried across the boundary of a segment. It
equals one on the section. -/
def reserve (x : Nat) := threes (x+1) + (threes (2*x+1) - 1)

/-- An adjustment to the odd-minus-even count, zero on odd inputs. Positive losses
reduce the balance supported by the arrivals. -/
def loss (x : Nat) :=
  if x%2 = 0 then
    if x%3 = 1 then threes (T x+1) + (2 - threes (2*x+1))
    else if x%3 = 0 then 1 else 0
  else 0

theorem weight_point (k : Nat) : weight (point k) = threes (4*k+3)+1 := by
  rw [weight, point, show 4*(27*k+20)+1 = 3*(3*(3*(4*k+3))) by omega,
      threes_mul (by omega), threes_mul (by omega), threes_mul (by omega)]
  omega

theorem weight_iff (x : Nat) : 0 < weight x ↔ InS x := by
  rw [weight, show 0 < threes (4*x+1) - 2 ↔ 3 ≤ threes (4*x+1) by omega,
      threes_ge (by omega), Nat.dvd_iff_mod_eq_zero, InS]
  change (4*x+1)%27 = 0 ↔ x%27 = 20
  omega

theorem reserve_S {x : Nat} (h : InS x) : reserve x = 1 := by
  unfold InS at h
  obtain ⟨a,ha⟩ : ∃ a, x+1 = 3*a ∧ a%3 ≠ 0 := ⟨(x+1)/3,by omega⟩
  rw [reserve, ha.1, threes_mul (by omega), threes_zero ha.2,
      threes_zero (x := 2*x+1) (by omega)]

/-- Each odd input contributes twice. All losses are nonnegative. -/
theorem balance_step (x : Nat) :
    2*(x%2) + reserve x + loss x = 1 + weight (T x) + reserve (T x) := by
  unfold reserve loss weight
  by_cases even : x%2 = 0
  · have e : 2*T x = x := by rw [T,ite_eq_left even]; omega
    rw [ite_eq_left even, show 4*T x+1 = 2*x+1 by omega, e]
    by_cases one : x%3 = 1
    · have pos : 0 < threes (2*x+1) := threes_pos (by omega) (by omega)
      rw [ite_eq_left one, threes_zero (x := x+1) (by omega)]
      omega
    rw [ite_eq_right one, threes_zero (x := 2*x+1) (by omega),
        threes_zero (x := T x+1) (by omega)]
    by_cases z : x%3 = 0
    · rw [ite_eq_left z, threes_zero (x := x+1) (by omega)]
      omega
    have pos : 0 < threes (x+1) := threes_pos (by omega) (by omega)
    rw [ite_eq_right z]
    omega
  · have e : 2*T x = 3*x+1 := by rw [T,ite_eq_right even]; omega
    have a : threes (T x+1) = threes (x+1)+1 := by
      rw [← threes_double, show 2*(T x+1) = 3*(x+1) by omega, threes_mul (by omega)]
    rw [ite_eq_right even, a, show 4*T x+1 = 3*(2*x+1) by omega, threes_mul (by omega),
        threes_zero (x := 2*T x+1) (by omega)]
    omega

/-- Sum of weights at times 1 through t. -/
def weights : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => weight (T x) + weights t (T x)

/-- Sum of losses at times 0 through t−1. -/
def losses : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => loss x + losses t (T x)

theorem balance (t x : Nat) :
    2*oddCount t x + reserve x + losses t x =
      t + weights t x + reserve (walk t x) := by
  induction t generalizing x with
  | zero => simp [oddCount, losses, weights, walk, orbit]
  | succ t ih =>
    rw [oddCount, losses, weights, show walk (t+1) x = walk t (T x) from rfl]
    have := balance_step x
    have := ih (T x)
    omega

theorem weights_last {t x : Nat} (pos : 0 < t)
    (miss : ∀ i, 0 < i → i < t → ¬ InS (walk i x)) :
    weights t x = weight (walk t x) := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simp [weights, walk, orbit]
    | succ s =>
      have no : ¬ 0 < weight (T x) := fun h =>
        miss 1 (by omega) (by omega) ((weight_iff _).mp h)
      rw [weights, Nat.eq_zero_of_not_pos no, Nat.zero_add]
      exact ih (x := T x) (by omega) (fun i hi lt => miss (i+1) (by omega) (by omega))

theorem weights_gap {x : Nat} (hx : 0 < x) : weights (gap x) x = weight (landing x) := by
  obtain ⟨pos,_,_,miss⟩ := gap_spec hx
  exact weights_last pos (fun i hi lt h => miss i hi lt (.inr h))

theorem landing_balance {x : Nat} (hx : InS x) (hy : InS (landing x)) :
    2*oddCount (gap x) x + losses (gap x) x = gap x + weight (landing x) := by
  have b := balance (gap x) x
  rw [weights_gap (by unfold InS at hx; omega), reserve_S hx,
      show walk (gap x) x = landing x from rfl, reserve_S hy] at b
  omega

theorem landing_growth {x : Nat} (hx : InS x) (hy : InS (landing x))
    (above : ∀ i, i < gap x → 32 < walk i x) (grow : x ≤ landing x) :
    gap x + 4*losses (gap x) x < 4*weight (landing x) := by
  have pos := (gap_spec (x := x) (by unfold InS at hx; omega)).1
  have := Excursion.growth_score pos above grow
  have := landing_balance hx hy
  omega

theorem section_balance {x t : Nat} (hx : InS x) (hy : InS (walk t x)) :
    2*oddCount t x + losses t x = t + weights t x := by
  have b := balance t x
  rw [reserve_S hx, reserve_S hy] at b
  omega

private theorem scaled {x t : Nat} (hx : InS x) (hy : InS (walk t x))
    (above : ∀ i, i < t → 32 < walk i x) :
    2^(t+4*losses t x) * (walk t x)^5 * (2^8*33^5)^(oddCount t x) ≤
    2^(4*weights t x) * x^5 * (100^5)^(oddCount t x) := by
  let h := oddCount t x
  have e : t+4*losses t x+8*h = 4*weights t x+5*t := by
    have := section_balance hx hy
    unfold h
    omega
  have p := Nat.pow_le_pow_left (Excursion.factor_bound above) 5
  have shift (b r : Nat) : (b^r)^5 = (b^5)^r := by
    rw [← Nat.pow_mul, Nat.mul_comm r 5, Nat.pow_mul]
  simp only [Nat.mul_pow] at p
  rw [← Nat.pow_mul 2 t, Nat.mul_comm t 5, shift 33, shift 100] at p
  calc
    _ = 2^(t+4*losses t x+8*h)*(33^5)^h*(walk t x)^5 := by
      change 2^(t+4*losses t x)*(walk t x)^5*(2^8*33^5)^h = _
      rw [Nat.mul_pow, ← Nat.pow_mul 2 8, Nat.pow_add 2 (t+4*losses t x)]
      ac_rfl
    _ = 2^(4*weights t x)*(2^(5*t)*(33^5)^h*(walk t x)^5) := by
      rw [e, Nat.pow_add 2 (4*weights t x)]
      ac_rfl
    _ ≤ 2^(4*weights t x)*((100^5)^h*x^5) := Nat.mul_le_mul_left _ p
    _ = _ := by unfold h; ac_rfl

/-- Between section points, a segment of halvings alone can attain equality. -/
theorem time_power {x t : Nat} (hx : InS x) (hy : InS (walk t x))
    (above : ∀ i, i < t → 32 < walk i x) :
    2^(t+4*losses t x)*(walk t x)^5 ≤ 2^(4*weights t x)*x^5 := by
  have p := Nat.pow_le_pow_left (by decide : 100^5 ≤ 2^8*33^5) (oddCount t x)
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left _ p) (scaled hx hy above))
    (Nat.pow_pos (by decide))

/-- The return estimate is strict whenever at least one input is odd. -/
theorem time_power_strict {x t : Nat} (hx : InS x) (hy : InS (walk t x))
    (above : ∀ i, i < t → 32 < walk i x) (odd : 0 < oddCount t x) :
    2^(t+4*losses t x)*(walk t x)^5 < 2^(4*weights t x)*x^5 := by
  have p := Nat.pow_lt_pow_left (by decide : 100^5 < 2^8*33^5) (Nat.ne_of_gt odd)
  have w : 0 < walk t x := walk_pos (by unfold InS at hx; omega) t
  have y : 0 < 2^(t+4*losses t x)*(walk t x)^5 :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos w)
  exact Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left p y) (scaled hx hy above))

/-- For a cycle the reserves agree at any cut. -/
theorem cycle_bound {x t : Nat} (pos : 0 < t)
    (above : ∀ i, i < t → 32 < walk i x) (loop : walk t x = x) :
    t + 4*losses t x < 4*weights t x := by
  have := Excursion.growth_score pos above (Nat.le_of_eq loop.symm)
  have b := balance t x
  rw [loop] at b
  omega

end Collatz.LandingBalance
