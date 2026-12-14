import CollatzAnalysis.SimpleResidue
import Collatz.PeakPosition

/-!
# How the order of rises and falls affects the peak

We measure errors in bits. The first estimate uses the minimum number
of changes required for a single climb followed by a single descent.
It relates height to elapsed time and the two endpoints without
requiring the total number of odd steps.

The second estimate charges each wrong rise less than a wrong fall.
The optimal cut is exactly the time of largest multiplier. This
allows an additive error bound independent of the length of the word.
All statements here are unconditional.
-/

namespace CollatzAnalysis.Clock

open Collatz Collatz.WordGrowth Collatz.WordShape Collatz.BandRecord

/-- Multiply the two height estimates, giving the second one weight
$\log_2(3/2)$, and take a logarithm. Now the length replaces both counts. -/
noncomputable def loss (x n : ℕ) : ℝ :=
  lg (x+1) + (kappa-1)*((n:ℝ)+lg (walk n x)) -
    lg (height x n+1) - (kappa-1)*lg (height x n)

theorem window_log {m a b : ℕ} (ha : 0 < a) (hb : 0 < b) (w : Window m a b) :
    (kappa-1)*m ≤ lg b - lg a ∧ lg b - lg a ≤ m := by
  have p := lg_le (by positivity) w.1
  have q := lg_le hb w.2
  rw [lg_mul (by positivity) ha,lg_mul (by positivity) hb,lg_pow,lg_two_pow] at p
  rw [lg_mul (by positivity) ha,lg_two_pow] at q
  unfold kappa
  constructor <;> linarith

theorem time_loss {x : ℕ} (pos : 0 < x) (n : ℕ) :
    kappa*(kappa-1)*distance x n ≤ loss x n ∧ loss x n ≤ kappa*distance x n := by
  have wp := walk_pos pos n
  have hp : 0 < height x n := walk_pos pos _
  have a := window_log hp (by positivity) (peak_from_end pos n)
  have b := window_log (by positivity) (by positivity) (peak_from_start pos n)
  rw [lg_mul (by positivity) wp,lg_two_pow] at a
  rw [lg_mul (by positivity) (Nat.succ_pos _), lg_mul (by positivity) (Nat.succ_pos _),
      lg_two_pow,lg_pow,← show kappa=lg 3 from rfl] at b
  have c : (oddCount n x:ℝ)+falls n x = n := by exact_mod_cast split_count n x
  have k : 0 ≤ kappa-1 := by linarith only [kappa_strict.1]
  unfold loss
  rw [← c]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a.1 k,b.1]
  linarith only [mul_le_mul_of_nonneg_left a.2 k,b.2]

theorem zero_iff {x : ℕ} (pos : 0 < x) (n : ℕ) : loss x n = 0 ↔ distance x n = 0 := by
  obtain ⟨a,b⟩ := time_loss pos n
  have k : 0 < kappa-1 := by linarith only [kappa_strict.1]
  constructor
  · intro h
    by_contra ne
    have d : (0:ℝ) < distance x n := by exact_mod_cast Nat.pos_of_ne_zero ne
    have p := mul_pos (mul_pos kappa_pos k) d
    linarith
  intro h
  rw [h,Nat.cast_zero,mul_zero] at a b
  exact le_antisymm b a

/-- Cost in bits of $b$ early falls and $g$ late rises. -/
noncomputable def cost (x n i : ℕ) : ℝ :=
  (falls i x : ℝ) + (kappa-1)*oddCount (n-i) (walk i x)

/-- Weighted distance of the trajectory word from a single climb and descent. -/
noncomputable def penalty (x n : ℕ) : ℝ := cost x n (coefficientTime x n)

theorem weight_pos (x n i : ℕ) : 0 < WordShape.weight x n i := by unfold WordShape.weight; positivity

theorem weight_log {x n i : ℕ} (le : i ≤ n) :
    lg (WordShape.weight x n i) - n = (kappa-1)*oddCount n x - cost x n i := by
  have c : (oddCount i x:ℝ)+falls i x = i := by exact_mod_cast split_count i x
  have s : (oddCount n x:ℝ) = oddCount i x + (oddCount (n-i) (walk i x):ℝ) := by
    exact_mod_cast (show oddCount n x = _ by rw [← oddCount_add,Nat.add_sub_of_le le])
  unfold WordShape.weight cost kappa
  rw [lg_mul (by positivity) (by positivity),lg_two_pow,lg_pow,Nat.cast_sub le,s]
  linarith

theorem optimal {x n i : ℕ} (le : i ≤ n) : penalty x n ≤ cost x n i := by
  have a := lg_le (weight_pos x n i) (weight_max le)
  have b := weight_log (x:=x) le
  have c := weight_log (x:=x) (coefficient_spec x n).1
  unfold penalty
  linarith

theorem cost_bounds (x n : ℕ) :
    (kappa-1)*distance x n ≤ penalty x n ∧ penalty x n ≤ distance x n := by
  have u := (distance_spec x n).2.1 _ (coefficient_spec x n).1
  have l : (distance x n:ℝ) ≤ misses x n (coefficientTime x n) := by exact_mod_cast u
  have a := optimal (x:=x) (distance_spec x n).1
  have k : 0 ≤ kappa-1 := by linarith only [kappa_strict.1]
  have h : kappa-1 ≤ 1 := by linarith only [kappa_strict.2]
  constructor
  · refine (mul_le_mul_of_nonneg_left l k).trans ?_
    unfold penalty cost misses
    rw [Nat.cast_add,mul_add]
    exact add_le_add_left (mul_le_of_le_one_left (by positivity) h) _
  refine a.trans ?_
  unfold cost distance misses
  rw [Nat.cast_add]
  exact add_le_add_right (mul_le_of_le_one_left (by positivity) h) _

/-- The gain in peak height over what the largest multiplier predicts. -/
noncomputable def gain (x n : ℕ) : ℝ :=
  lg (height x n) - lg x - (kappa-1)*oddCount n x + penalty x n

/-- Base-two logarithm of the final residue. -/
noncomputable def logResidue (x n : ℕ) : ℝ :=
  lg (walk n x) + n - kappa*oddCount n x - lg x

theorem gain_bounds {x : ℕ} (pos : 0 < x) (n : ℕ) :
    0 ≤ gain x n ∧ gain x n ≤ logResidue x n := by
  have hp : 0 < height x n := walk_pos pos _
  have c := weight_log (x:=x) (coefficient_spec x n).1
  have a := lg_le (Nat.mul_pos (weight_pos _ _ _) pos) (weighted_lower x n)
  have b := lg_le (Nat.mul_pos (by positivity) hp) (weighted_upper x n)
  rw [lg_mul (weight_pos _ _ _) pos,lg_mul (by positivity) hp,lg_two_pow] at a
  rw [lg_mul (by positivity) hp,lg_mul (weight_pos _ _ _) (walk_pos pos _),lg_pow,
      ← show kappa=lg 3 from rfl] at b
  unfold gain logResidue penalty
  constructor <;> linarith

theorem gain_uniform {x : ℕ} (pos : 0 < x) (n : ℕ) : gain x n < 1000 := by
  let p := peakTime x n
  have sp : Simple p x := fun i j ij le => peak_simple x n i j ij (by unfold p at le; omega)
  have v := product_upper (n:=1000) le_rfl pos sp
  have a := lg_strict (Nat.mul_pos (Nat.two_pow_pos _) (walk_pos pos _)) v
  have c := optimal (x:=x) (i:=p) (peak_spec x n).1
  have m := split_count p x
  have e : (oddCount p x:ℝ)+falls p x = p := by exact_mod_cast m
  have eq : (oddCount n x:ℝ)=oddCount p x + (oddCount (n-p) (walk p x):ℝ) := by
    have h : p ≤ n := (peak_spec x n).1
    exact_mod_cast (show oddCount n x = _ by rw [← oddCount_add,Nat.add_sub_of_le h])
  rw [lg_mul (by positivity) (walk_pos pos _),lg_mul (by positivity) (by positivity),
      lg_mul (by positivity) pos,lg_two_pow,lg_two_pow,lg_pow,← show kappa=lg 3 from rfl] at a
  norm_num only [Nat.cast_ofNat] at a
  unfold cost at c
  unfold gain
  rw [show height x n=walk p x from rfl,eq]
  linarith only [a,c,e]

/-!
## Eliminating the rise count

Subtract the weighted penalty from the logarithmic prediction
$(\lg x+(\kappa-1)(n+\lg z))/\kappa$, where $z$ is the endpoint.
After multiplying the error by $\kappa$ we get the gain times
$\kappa$ minus $(\kappa-1)$ times the log residue. The interval for
the error therefore has exactly the width of the log residue.
-/

noncomputable def deviation (x n : ℕ) : ℝ :=
  kappa*(lg (height x n)+penalty x n) - lg x - (kappa-1)*((n:ℝ)+lg (walk n x))

theorem deviation_bounds {x : ℕ} (pos : 0 < x) (n : ℕ) :
    -(kappa-1)*logResidue x n ≤ deviation x n ∧
      deviation x n ≤ logResidue x n := by
  have id : deviation x n = kappa*gain x n - (kappa-1)*logResidue x n := by
    unfold deviation gain logResidue
    ring
  rw [id]
  obtain ⟨l,h⟩ := gain_bounds pos n
  constructor
  · linarith only [mul_nonneg kappa_pos.le l]
  linarith only [mul_le_mul_of_nonneg_left h kappa_pos.le]

theorem residue_uniform {x n : ℕ} (pos : 0 < x) (sp : Simple n x) :
    logResidue x n < 1000 := by
  have h := product_upper (n:=1000) le_rfl pos sp
  have a := lg_strict (Nat.mul_pos (Nat.two_pow_pos _) (walk_pos pos _)) h
  rw [lg_mul (by positivity) (walk_pos pos _),lg_mul (by positivity) (by positivity),
      lg_mul (by positivity) pos,lg_two_pow,lg_two_pow,lg_pow,← show kappa=lg 3 from rfl] at a
  norm_num only [Nat.cast_ofNat] at a
  unfold logResidue
  linarith only [a]

theorem terminal_prediction {x n : ℕ} (pos : 0 < x) (first : FallClock.FirstOne x n) :
    -(kappa-1)*1000 < kappa*(lg (height x n)+penalty x n) - lg x - (kappa-1)*n ∧
    kappa*(lg (height x n)+penalty x n) - lg x - (kappa-1)*n < 1000 := by
  have q := deviation_bounds pos n
  have r := residue_uniform pos (distinct_to_one first)
  have k : 0 < kappa-1 := by linarith only [kappa_strict.1]
  unfold deviation at q
  rw [first.1,show lg 1 = 0 by simp [lg],add_zero] at q
  exact ⟨by linarith only [q.1,mul_lt_mul_of_pos_left r k],q.2.trans_lt r⟩

end CollatzAnalysis.Clock
