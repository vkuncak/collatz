module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Positivity

/-!
# An integer estimate for the number of choices

In the expansion of (1+a)^((a+1)n), take the most frequent
number of copies of 1, namely n. There are (a+1)n+1 summands,
so we lose only that linear factor compared with the whole sum.
We keep the estimates in the naturals throughout.
-/

@[expose] public section

namespace CollatzAnalysis

open Finset

/-- The contribution with $i$ choices of 1 and $L-i$ choices of $a$ in the
binomial expansion of $(1+a)^L$. -/
def binomialMass (a L i : ℕ) := a^(L-i)*L.choose i

theorem adjacent {i L : ℕ} (a : ℕ) (lt : i < L) :
    binomialMass a L (i+1) * (a*(i+1)) = binomialMass a L i * (L-i) := by
  unfold binomialMass
  calc
    _ = a^(L-(i+1))*a*(L.choose (i+1)*(i+1)) := by ring
    _ = _ := by
      rw [Nat.choose_succ_right_eq,← pow_succ,show L-(i+1)+1=L-i by omega,mul_assoc]

theorem most_mass {a : ℕ} (pos : 0 < a) {i L n : ℕ} (eq : L=(a+1)*n)
    (le : i ≤ L) : binomialMass a L i ≤ binomialMass a L n := by
  rw [add_mul,one_mul] at eq
  rcases le_total i n with b|b
  · have inc (j : ℕ) (lt : j < n) : binomialMass a L j ≤ binomialMass a L (j+1) := by
      have lower := Nat.mul_le_mul_left a (show j+1 ≤ n by omega)
      have h : a*(j+1) ≤ L-j := by omega
      apply le_of_mul_le_mul_right _ (show 0<a*(j+1) by positivity)
      rw [adjacent a (show j<L by omega)]
      exact Nat.mul_le_mul_left _ h
    have grow (j : ℕ) (lo : i ≤ j) (hi : j ≤ n) : binomialMass a L i ≤ binomialMass a L j := by
      induction j, lo using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (inc j hi)
    exact grow n b le_rfl
  · have dec (j : ℕ) (lo : n ≤ j) (hi : j < L) : binomialMass a L (j+1) ≤ binomialMass a L j := by
      have upper := Nat.mul_le_mul_left a (show n ≤ j+1 by omega)
      have h : L-j ≤ a*(j+1) := by omega
      apply le_of_mul_le_mul_right _ (show 0<a*(j+1) by positivity)
      rw [adjacent a hi]
      exact Nat.mul_le_mul_left _ h
    induction i, b using Nat.le_induction with
    | base => exact le_rfl
    | succ j lo ih => exact (dec j lo le).trans (ih (by omega))

theorem binomial_lower {a : ℕ} (pos : 0 < a) (n : ℕ) :
    (a+1)^((a+1)*n) ≤ ((a+1)*n+1) * (a^(a*n) * ((a+1)*n).choose n) := by
  let L := (a+1)*n
  have sum : (a+1)^L = ∑ i ∈ range (L+1), binomialMass a L i := by
    rw [add_comm,add_pow]
    simp [binomialMass]
  have bound : (a+1)^L ≤ ∑ _i ∈ range (L+1), binomialMass a L n := by
    rw [sum]
    exact sum_le_sum (fun i hi => most_mass pos rfl (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,binomialMass,show L-n=a*n by unfold L; ring_nf; omega] at bound
  exact bound

/-- A compact certificate for exponential growth of the cardinality.
The denominator 12 leaves room to absorb the linear loss using
1/48 of the exponent and still keep 1/16. -/
def Rate (a b s : ℕ) : Prop :=
  2^(12*s+1)*a^(12*a*b) ≤ (a+1)^(12*(a+1)*b)

theorem rate_bound {a b s : ℕ} (pos : 0<a) (test : Rate a b s) (n : ℕ) :
    2^(s*n+n/12) ≤ ((a+1)*(b*n)+1)*((a+1)*(b*n)).choose (b*n) := by
  have r : 2^(s*n+n/12)*a^(a*(b*n)) ≤ (a+1)^((a+1)*(b*n)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
    have h := Nat.pow_le_pow_left test n
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at h
    rw [show a*(b*n)*12=12*a*b*n by ring,
        show (a+1)*(b*n)*12=12*(a+1)*b*n by ring]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) ?_)) h
    rw [add_mul,add_mul,one_mul,mul_assoc 12,mul_comm 12]
    omega
  apply le_of_mul_le_mul_right _ (show 0<a^(a*(b*n)) by positivity)
  refine le_trans (r.trans (binomial_lower pos (b*n))) ?_
  apply le_of_eq
  ring

theorem absorb_linear {n : ℕ} (lo : 960 ≤ n) : 64*n+1 ≤ 2^(n/48) := by
  have aux (j : ℕ) (h : 20 ≤ j) : 64*48*(j+1)+1 ≤ 2^j := by
    induction j, h using Nat.le_induction with
    | base => decide
    | succ j _ ih =>
      rw [pow_succ]
      omega
  exact le_trans (by omega) (aux (n/48) (by omega))

theorem choices {a b s n : ℕ} (pos : 0<a) (modest : (a+1)*b ≤ 64)
    (test : Rate a b s) (lo : 960 ≤ n) :
    2^(s*n+n/16) ≤ ((a+1)*(b*n)).choose (b*n) := by
  let u := (a+1)*(b*n)
  have lin : u+1 ≤ 2^(n/48) := by
    apply le_trans _ (absorb_linear lo)
    unfold u
    rw [← mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right n modest) _
  apply le_of_mul_le_mul_left _ (show 0<u+1 by omega)
  refine le_trans ?_ (rate_bound pos test n)
  refine le_trans (Nat.mul_le_mul_right _ lin) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Reserve the very first fall for the common prefix. -/
theorem reserve_one {a r u : ℕ} (p : 0<r) (le : (a+1)*r ≤ u) :
    ((a+1)*r).choose r ≤ (a+1)*u.choose (r-1) := by
  let v := (a+1)*r
  have h := Nat.choose_succ_right_eq v (r-1)
  rw [Nat.sub_add_cancel p] at h
  apply le_of_mul_le_mul_right _ p
  rw [h]
  calc
    _ ≤ u.choose (r-1) * v := Nat.mul_le_mul
      (Nat.choose_le_choose _ le) (Nat.sub_le _ _)
    _ = _ := by unfold v; ring

theorem suffix_count {a b s n u : ℕ} (pos : 0<a) (one : 0<b)
    (modest : (a+1)*b ≤ 64) (test : Rate a b s) (lo : 960 ≤ n)
    (le : (a+1)*(b*n) ≤ u) :
    2^(s*n+n/16) ≤ 64*u.choose (b*n-1) := by
  have cap : a+1 ≤ 64 := by
    have := Nat.mul_le_mul_left (a+1) (show 1≤b by omega)
    omega
  exact le_trans (choices pos modest test lo) ((reserve_one
    (Nat.mul_pos one (by omega)) le).trans (Nat.mul_le_mul_right _ cap))

theorem rate13 : Rate 12 1 5 := by unfold Rate; decide +kernel

set_option exponentiation.threshold 512 in
theorem rate9 : Rate 8 4 18 := by unfold Rate; decide +kernel

end CollatzAnalysis
