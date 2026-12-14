import CollatzAnalysis.WalkTilt

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Real

/-!
# Turning a count into a bound at every time

Suppose we can start with a fixed positive share of
ballot words at every sufficiently late time. The
weight transfer from `Survival.packing` bounds this
share by two successive geometric sums applied to
the proportions of live words.

The following elementary fact about sequences removes
both sums. A nonincreasing sequence cannot become too
small if the two sums together stay above a fixed floor.
Sum from time zero to time $N$. Each geometric sum
increases this total by at most its geometric series.
Any fixed initial segment becomes negligible after
division by $N$.
-/

def smooth (b : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), b^i * u (n-i)

def partialSum (u : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, u i

theorem smooth_step (b : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    smooth b u (n+1) = u (n+1)+b*smooth b u n := by
  rw [smooth,smooth,sum_range_succ',mul_sum]
  simp only [Nat.succ_sub_succ_eq_sub,pow_succ',mul_assoc,pow_zero,one_mul,Nat.sub_zero]
  rw [add_comm]

theorem smooth_nonneg {b : ℝ} {u : ℕ → ℝ} (a : 0≤b) (p : ∀ m, 0≤u m) (n : ℕ) :
    0≤smooth b u n := sum_nonneg fun _ _ => mul_nonneg (pow_nonneg a _) (p _)

theorem partial_step (u : ℕ → ℝ) (n : ℕ) : partialSum u (n+1)=partialSum u n+u n :=
  sum_range_succ ..

theorem smooth_total (b : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    partialSum (smooth b u) (n+1) = partialSum u (n+1)+b*partialSum (smooth b u) n := by
  induction n with
  | zero => simp [partialSum,smooth]
  | succ n ih =>
    rw [partial_step _ (n+1),partial_step u (n+1),smooth_step]
    linarith [congrArg (b*·) (partial_step (smooth b u) n)]

theorem smooth_bound {b : ℝ} {u : ℕ → ℝ} (a : 0≤b) (p : ∀ m, 0≤u m) (n : ℕ) :
    (1-b)*partialSum (smooth b u) n ≤ partialSum u n := by
  cases n with
  | zero => simp [partialSum]
  | succ n =>
    have d := mul_nonneg a (smooth_nonneg a p n)
    linarith [smooth_total b u n,congrArg (b*·) (partial_step (smooth b u) n)]

theorem twice_bound {a b : ℝ} {u : ℕ → ℝ} (ha : 0≤a) (hb : 0≤b) (c : a≤1)
    (p : ∀ m, 0≤u m) (n : ℕ) :
    (1-a)*(1-b)*partialSum (smooth b (smooth a u)) n ≤ partialSum u n := by
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left
    (smooth_bound hb (smooth_nonneg ha p) n) (by linarith)) (smooth_bound ha p n)

theorem tail_upper {u : ℕ → ℝ} (d : Antitone u) (p : ∀ m, 0≤u m) (i n : ℕ) :
    partialSum u n ≤ partialSum u i + n*u i := by
  rcases le_total n i with h|h
  · have b : partialSum u n≤partialSum u i :=
      sum_le_sum_of_subset_of_nonneg (range_mono h) (fun m _ _ => p m)
    exact le_add_of_le_of_nonneg b (mul_nonneg (Nat.cast_nonneg _) (p _))
  induction h with
  | refl => exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (p _))
  | @step m l ih =>
    rw [partial_step,Nat.cast_succ]
    linarith [d l]

theorem tail_lower {u : ℕ → ℝ} (p : ∀ m, 0≤u m)
    {i : ℕ} {c : ℝ} (h : ∀ m, c≤u (i+m)) (n : ℕ) :
    n*c ≤ partialSum u (i+n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact sum_nonneg fun m _ => p m
  | succ n ih =>
    rw [← Nat.add_assoc,partial_step,Nat.cast_succ]
    linarith [h n]

theorem transfer {a b c : ℝ} {u : ℕ → ℝ} (ha : 0≤a) (hb : 0≤b) (ca : a≤1) (cb : b≤1)
    (p : ∀ m, 0≤u m) (d : Antitone u) {k : ℕ}
    (h : ∀ m, c≤smooth b (smooth a u) (k+m)) (n : ℕ) :
    (1-a)*(1-b)*c≤u n := by
  have q (l : ℕ) : (l:ℝ)*((1-a)*(1-b)*c-u n) ≤ partialSum u n + k*u n := by
    have v := tail_lower (smooth_nonneg hb (smooth_nonneg ha p)) h l
    have e := mul_le_mul_of_nonneg_left v
      (mul_nonneg (sub_nonneg.mpr ca) (sub_nonneg.mpr cb))
    have j := (e.trans (twice_bound ha hb ca p _)).trans (tail_upper d p n (k+l))
    rw [Nat.cast_add] at j
    linarith
  by_contra! t
  have m := sub_pos.mpr t
  obtain ⟨l,g⟩ := exists_nat_gt ((partialSum u n + k*u n)/((1-a)*(1-b)*c-u n))
  exact not_lt_of_ge (q l) ((div_lt_iff₀ m).mp g)

def shrink (z r : ℝ) := 2/(1+z)*exp r

theorem shrink_pos {z : ℝ} (hz : 0<z) (r : ℝ) : 0<shrink z r := by unfold shrink;positivity

theorem smooth_packing {z r : ℝ} (hz : 0<z) (hr : 0≤r) (n : ℕ) :
    mass z (budget 2 (fun _ => True)) n ≤
      2*smooth (shrink z r) (smooth (tilt z r) (wins z)) n := by
  refine le_trans (packing (Q:=fun _ _ => True) hz (by intros;trivial)) ?_
  rw [smooth,mul_sum]
  apply sum_le_sum
  intro g _
  rw [smooth,mul_sum,mul_sum]
  apply sum_le_sum
  intro m _
  have a : mass z (back (fun _ => True)) (n-g-m) ≤ wins z (n-g-m) :=
    mass_mono hz _ (fun _ h => h.1)
  have pos := tilt_pos hz r
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (front_le hz hr m g) (by positivity)) a
      (mass_nonneg hz _ _) (by positivity)) ?_
  rw [shrink,mul_pow]
  push_cast
  exact le_of_eq (by ring)

theorem positive_floor {z r : ℝ} (hz : 0<z) (hr : 0<r) (l : r≤log 2)
    (b : tilt z r<1) (a : shrink z r<1)
    {k : ℕ} (h : exp (-r*(kappa-1))^k * (1/(1-tilt z r)) ≤ 1/4) (n : ℕ) :
    (1-tilt z r)*(1-shrink z r)*(riseChance z ^ k / 4) ≤ wins z n := by
  apply transfer (k:=k) (tilt_pos hz _).le (shrink_pos hz _).le b.le a.le
    (mass_nonneg hz Live) (wins_le hz)
  intro j
  change _ ≤ smooth (shrink z r) (smooth (tilt z r) (wins z)) (k+j)
  linarith [(safe_mass hz hr l b h j).trans (smooth_packing hz hr.le (k+j))]

end

end CollatzAnalysis.Survival
