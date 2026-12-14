import Collatz.WordShape

/-!
# When should we expect the peak?

For one finite trajectory we compare three times, including
time zero. Write $h_i$ for the number of rises before time $i$.

* $C$ maximizes $3^{h_i}/2^i$. This ignores each added one
  (`coefficientTime`).
* $P$ is the earliest time at the largest height (`peakTime`).
* $A$ is the first time at the greatest excess of rises over
  falls (`balanceTime`).

Reading the word without the starting value gives $C$ and $A$.
They bracket the answer, $C\le P\le A$. Before $C$, ignoring
the positive additions already predicts a larger value coming.
After $A$, even granting each rise a factor of two cannot beat
the height at $A$.

To search for $C$ in Lean we give every coefficient the common
denominator $2^n$. The maximum is unique, because no positive
power of two is a power of three.
-/

namespace Collatz.WordShape

open WordGrowth FallClock

/-- Numerator over the common denominator $2^n$ for $i\le n$. -/
def weight (x n i : Nat) := 3^oddCount i x * 2^(n-i)

/-- Time at which the uncorrected multiplier is largest. -/
def coefficientTime (x n : Nat) := firstMax (fun i => weight x n i) n

theorem weight_lt_iff {x n i j : Nat} (le : i ≤ j) (top : j ≤ n) :
    weight x n i < weight x n j ↔ 2^(j-i) < 3^oddCount (j-i) (walk i x) := by
  have diff : oddCount j x = oddCount i x + oddCount (j-i) (walk i x) := by
    rw [← oddCount_add,Nat.add_sub_of_le le]
  unfold weight
  rw [diff,Nat.pow_add,show n-i=j-i+(n-j) by omega,Nat.pow_add 2,← Nat.mul_assoc]
  constructor
  · intro h
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right h)
  intro h
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))) (Nat.two_pow_pos _)

theorem weight_gt_iff {x n i j : Nat} (le : i ≤ j) (top : j ≤ n) :
    weight x n j < weight x n i ↔ 3^oddCount (j-i) (walk i x) < 2^(j-i) := by
  have diff : oddCount j x = oddCount i x + oddCount (j-i) (walk i x) := by
    rw [← oddCount_add,Nat.add_sub_of_le le]
  unfold weight
  rw [diff,Nat.pow_add,show n-i=j-i+(n-j) by omega,Nat.pow_add 2,← Nat.mul_assoc]
  constructor
  · intro h
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right h)
  intro h
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))) (Nat.two_pow_pos _)

theorem odd_ne_even (g : Nat) {r : Nat} (pos : 0 < r) : 3^g ≠ 2^r := by
  intro eq
  have a : 3^g%2=1 := by
    rw [Nat.pow_mod,show 3%2=1 by decide,Nat.one_pow]
  rw [eq,show r=r-1+1 by omega,Nat.pow_succ] at a
  omega

theorem coefficient_spec (x n : Nat) :
    coefficientTime x n ≤ n ∧ ∀ i, i ≤ n → i ≠ coefficientTime x n →
      weight x n i < weight x n (coefficientTime x n) := by
  obtain ⟨le,all,first⟩ := firstMax_spec (fun i => (weight x n i:Int)) n
  change coefficientTime x n ≤ n at le
  refine ⟨le,fun i hi ne => ?_⟩
  by_cases b : i < coefficientTime x n
  · exact Int.ofNat_lt.mp (first i b)
  have lt : coefficientTime x n < i := by omega
  have h : weight x n i ≤ weight x n (coefficientTime x n) := Int.ofNat_le.mp (all i hi)
  have w := mt (weight_lt_iff (x:=x) (Nat.le_of_lt lt) hi).mpr (Nat.not_lt_of_ge h)
  exact (weight_gt_iff (Nat.le_of_lt lt) hi).mpr
    (Nat.lt_of_le_of_ne (Nat.le_of_not_gt w) (odd_ne_even _ (by omega)))

theorem increases {x r : Nat} (pos : 0 < x) (lt : 2^r < 3^oddCount r x) :
    x < walk r x := by
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right lt pos) (TwoSided.backward r x))

theorem excess_pos {x r : Nat} (pos : 0 < x) (lt : x < walk r x) :
    0 < Record.excess r x := by
  have a := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos r)) (at_most_double pos r))
  rw [show 4=2^2 by decide,← Nat.pow_mul] at a
  have b : r < 2*oddCount r x := Nat.lt_of_not_ge fun h =>
    Nat.not_le_of_gt a (Nat.pow_le_pow_right (by decide) h)
  unfold Record.excess
  omega

theorem bracket {x : Nat} (pos : 0 < x) (n : Nat) :
    coefficientTime x n ≤ peakTime x n ∧ peakTime x n ≤ balanceTime x n := by
  obtain ⟨c,cmax⟩ := coefficient_spec x n
  obtain ⟨p,pmax,early⟩ := peak_spec x n
  obtain ⟨b,bmax,_⟩ := distance_spec x n
  have sub {i j : Nat} (le : i ≤ j) : walk (j-i) (walk i x) = walk j x := by
    unfold walk
    rw [← orbit_add,Nat.add_sub_of_le le]
  constructor
  · apply Nat.le_of_not_gt
    intro lt
    have cmp := (weight_lt_iff (Nat.le_of_lt lt) c).mp (cmax _ p (by omega))
    have high := increases (walk_pos pos _) cmp
    rw [sub (Nat.le_of_lt lt)] at high
    exact Nat.not_le_of_gt high (pmax _ c)
  apply Nat.le_of_not_gt
  intro lt
  have rise := early _ lt
  unfold height at rise
  rw [← sub (Nat.le_of_lt lt)] at rise
  have gain := excess_pos (walk_pos pos _) rise
  have ord := bmax _ p
  have a := miss_balance (x:=x) b
  have s := miss_balance (x:=x) p
  have d := Record.excess_add (balanceTime x n) (peakTime x n - balanceTime x n) x
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt)] at d
  unfold distance at ord
  omega

/-!
## A bound in numbers of steps

The balance maximum has time $A=H+b-g$ where $b+g=d$, so $P\le H+d$.
If the peak occurs $r$ steps before $H$, its cut has at least $r$
mistakes. Our peak estimate gives $(3/2)^r\le 2^d$, hence
$r\le d/\log_2(3/2)$, and in particular $r\le 2d$. A word very
close to a single climb and descent has its peak near time $H$
even if the trajectory is long.
-/

theorem early_peak {x : Nat} (pos : 0 < x) (n : Nat) :
    let r := oddCount n x - peakTime x n
    3^r ≤ 2^(r + distance x n) := by
  have lp := (peak_spec x n).1
  have m := miss_balance (x:=x) lp
  have := split_count (peakTime x n) x
  unfold Record.excess at m
  have bound : oddCount n x - peakTime x n ≤ misses x n (peakTime x n) := by omega
  have l := (from_end pos lp).lower bound
  have h := (peak_from_end pos n).2
  have a := Nat.le_trans l (Nat.mul_le_mul_left _ h)
  rw [← Nat.mul_assoc,← Nat.pow_add] at a
  exact Nat.le_of_mul_le_mul_right a (walk_pos pos _)

theorem location {x : Nat} (pos : 0 < x) (n : Nat) :
    peakTime x n ≤ oddCount n x + distance x n ∧
    oddCount n x ≤ peakTime x n + 2*distance x n := by
  have b := (bracket pos n).2
  have bs := (distance_spec x n).1
  have a := miss_balance (x:=x) bs
  rw [← distance] at a
  have cut := split_count (balanceTime x n) x
  have low : falls (balanceTime x n) x ≤ distance x n := Nat.le_add_right _ _
  unfold Record.excess at a
  refine ⟨by omega,?_⟩
  let r := oddCount n x - peakTime x n
  have c : 3^r ≤ 2^(r + distance x n) := early_peak pos n
  by_cases e : r = 0
  · unfold r at e; omega
  have v := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left (by decide : 2^3<3^2) e)
    (by rw [← Nat.pow_mul,Nat.mul_comm 2,Nat.pow_mul]
        exact Nat.pow_le_pow_left c 2)
  rw [← Nat.pow_mul,← Nat.pow_mul] at v
  have z : 3*r < (r+distance x n)*2 := Nat.lt_of_not_ge fun g =>
    Nat.not_le_of_gt v (Nat.pow_le_pow_right (by decide) g)
  unfold r at z
  omega

theorem exact_time {x n : Nat} (pos : 0 < x) (sorted : distance x n = 0) :
    peakTime x n = oddCount n x := by
  have := location pos n
  omega

/-!
## The largest multiplier approximates the peak

Write $U_i=3^{h_i}/2^i$. Dropping all the added ones gives
$U_C x\le Y$. Apply the same reasoning to the suffix after
$P$. Since $U_P\le U_C$, it gives $Y\le U_C z/U_n$. Thus
the uncertainty factor is at most $z/(U_n x)$, the residue
of the whole segment. Here $z$ is its final value.

The first visit to a maximum always has a simple prefix.
This lets the Mathlib development bound the error independently
of $n$, even when the path goes around a loop after the peak.
-/

theorem peak_simple (x n : Nat) : BandRecord.Simple (peakTime x n+1) x := by
  intro i j lt le eq
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ peakTime x n)
  have h : walk (i+u) x = height x n := by
    rw [height,e,walk,orbit_add,orbit_add T j,show orbit T i x = orbit T j x from eq]
  exact Nat.ne_of_lt ((peak_spec x n).2.2 (i+u) (by omega)) h

theorem weight_max {x n i : Nat} (le : i ≤ n) :
    weight x n i ≤ weight x n (coefficientTime x n) := by
  by_cases e : i=coefficientTime x n
  · rw [e]; exact Nat.le_refl _
  exact Nat.le_of_lt ((coefficient_spec x n).2 i le e)

theorem weighted_lower (x n : Nat) :
    weight x n (coefficientTime x n)*x ≤ 2^n*height x n := by
  let i := coefficientTime x n
  have le : i ≤ n := (coefficient_spec x n).1
  have w : weight x n i*x = 2^(n-i) * (3^oddCount i x*x) := by unfold weight; ac_rfl
  rw [w]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (TwoSided.backward i x)) ?_
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le]
  exact Nat.mul_le_mul_left _ ((peak_spec x n).2.1 _ le)

theorem weighted_upper (x n : Nat) :
    3^oddCount n x * height x n ≤ weight x n (coefficientTime x n)*walk n x := by
  let p := peakTime x n
  have le : p ≤ n := (peak_spec x n).1
  have h := Nat.mul_le_mul_left (3^oddCount p x) (TwoSided.backward (n-p) (walk p x))
  rw [← Nat.mul_assoc,← Nat.pow_add,← oddCount_add,
      show walk (n-p) (walk p x)=walk (p+(n-p)) x from (orbit_add _ _ _ _).symm,
      Nat.add_sub_of_le le,← Nat.mul_assoc] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (weight_max le))

/-!
## A case where both predictions miss

In 36 steps from 387, the largest multiplier occurs at step 2.
It gives height 872. The peak 890 comes at step 29. At step
36 the balance sets another record, but the actual value is 566.
For comparison all three times agree at step 45 on the way from
27 to 1. That word still has $d=20$ misplaced steps.
-/

theorem three_times :
    coefficientTime 387 36 = 2 ∧ peakTime 387 36 = 29 ∧ balanceTime 387 36 = 36 ∧
    walk 2 387 = 872 ∧ height 387 36 = 890 ∧ walk 36 387 = 566 ∧ distance 387 36 = 13 := by
  decide +kernel

theorem twenty_seven :
    coefficientTime 27 70 = 45 ∧ peakTime 27 70 = 45 ∧ balanceTime 27 70 = 45 ∧
    height 27 70 = 4616 ∧ walk 70 27 = 1 ∧ distance 27 70 = 20 := by
  decide +kernel

end Collatz.WordShape
