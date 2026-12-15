import CollatzAnalysis.EditWeights

/-!
# Identify close counts with small states

The size bound for a block only involves its first state. At a
good position the ratio of the remaining multiplier to the best
one exceeds a third, so this state is at most three times the
unrounded inverse estimate. The estimate exceeds the minimum by
less than n + 1. A first visit from this minimum has no repeats.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

variable {k n y x i s : ℕ} {w : Word}

def pathCounts (x i : ℕ) : ℤ := oddCount i x

theorem state_distinct {I : Finset ℕ} (d : BandRecord.Simple s x)
    (L : ∀ i ∈ I, i<s) (u : ∀ i ∈ I, walk i x<2^k) :
    DistinctAt (pathCounts x) I k := by
  intro i a j b e
  apply identify_block d (L i a) (L j b) (u i a) (u j b)
  intro r m
  have t := e r m
  simp only [rising,decide_eq_decide,pathCounts,read_count,Int.ofNat_lt] at t
  omega

theorem suffix_state (n : ℕ) (a : Line w x y) (h : i≤w.length) :
    payRatio n y w * prefixPay w i * walk i x ≤ (2:ℝ)^n*y/profile n y := by
  have e : (3:ℝ)^ones w*2^i*walk i x≤2^w.length*3^ones (w.take i)*y := by
    exact_mod_cast suffix_lower a h
  have p := pos_profile n y
  unfold payRatio prefixPay
  field_simp
  exact e

theorem rounded_upper (n y : ℕ) :
    (2:ℝ)^n*y/profile n y < (leastInput n y:ℝ)+n+1 := by
  rw [div_lt_iff₀ (pos_profile n y)]
  have p : 0<profile n y := Nat.lt_of_lt_of_le (Nat.two_pow_pos n) (profile_bounds n y).1
  have u : 2^n*y/profile n y≤leastInput n y+n := by
    change profileStart n y≤_
    have d := excess_quarter n y
    unfold excess at d
    omega
  have v := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_of_le u)
  exact_mod_cast v

theorem good_state (a : Line w (leastInput n y) y) (h : i≤w.length)
    (g : 1/3 < payRatio n y w*prefixPay w i) :
    walk i (leastInput n y) < 3*(leastInput n y+n+1) := by
  have p := mul_le_mul_of_nonneg_right g.le (Nat.cast_nonneg (α:=ℝ) (walk i (leastInput n y)))
  have c : (walk i (leastInput n y):ℝ)<3*((leastInput n y:ℝ)+n+1) := by
    linarith only [p,suffix_state n a h,rounded_upper n y]
  exact_mod_cast c

noncomputable def targetCounts (n y : ℕ) (w : Word) :=
  staircase alpha (-phase3 (payRatio n y w))

theorem good_iff (a : Line w (leastInput n y) y) (l : w.length≤n) (h : i≤w.length) :
    1/3 < payRatio n y w*prefixPay w i ↔
    pathCounts (leastInput n y) i=targetCounts n y w i := by
  rw [tight_count (payRatio_pos ..) (pay_cap a l h),pathCounts,prefix_rises a h]
  rfl

theorem departures_eq (a : Line w (leastInput n y) y) (l : w.length≤n) :
    departures (pathCounts (leastInput n y)) (targetCounts n y w) w.length =
      thinCount (payRatio n y w) w := by
  apply sum_congr rfl
  intro i h
  simp only [wrongAt,ne_eq,← good_iff a l (mem_range.mp h).le,not_lt]

theorem invert_blocks (a : Line w (leastInput n y) y) (l : w.length≤n)
    (d : OwnRow (leastInput n y) w.length) (b : 3*(leastInput n y+n+1)≤2^k) :
    DistinctAt (pathCounts (leastInput n y))
      (startsAt (pathCounts (leastInput n y)) (targetCounts n y w) w.length k) k := by
  apply state_distinct (simple_first d)
  · intro i h
    have := mem_range.mp (mem_filter.mp h).1
    omega
  intro i h
  obtain ⟨m,u⟩ := mem_filter.mp h
  have z := mem_range.mp m
  have le : i≤w.length := by omega
  exact lt_of_lt_of_le (good_state a le ((good_iff a l le).mpr u)) b

theorem no_departures (a : Line w (leastInput n y) y) (l : w.length≤n)
    (d : OwnRow (leastInput n y) w.length) (b : 3*(leastInput n y+n+1)≤2^k)
    (u : thinCount (payRatio n y w) w=0) : w.length ≤ 2*k+1 := by
  have t := starts_lower (pathCounts (leastInput n y)) (targetCounts n y w) w.length k
  have e := (departures_eq a l).trans u
  have z := cost_free (invert_blocks a l d b) alpha (-phase3 (payRatio n y w))
    (s:=w.length) (filter_subset ..) e
  omega

theorem length_edits {η : ℝ} (u : 0<η) (a : Line w (leastInput n y) y) (l : w.length≤n)
    (d : OwnRow (leastInput n y) w.length) (b : 3*(leastInput n y+n+1)≤2^k) :
    (w.length:ℝ) ≤ k + editFactor η * thinCount (payRatio n y w) w +
      ((k:ℝ)+1)*exp (2*η*k) := by
  rw [← departures_eq a l]
  exact edit_size alpha _ (invert_blocks a l d b) u

theorem short_witness (n y : ℕ) :
    ∃ w : Word, Line w (leastInput n y) y ∧ w.length≤n ∧ OwnRow (leastInput n y) w.length := by
  obtain ⟨s,l,g,u⟩ := first_minimum n y
  obtain ⟨w,e,t⟩ := path_word (leastInput n y) s
  change orbit T s _ = y at g
  rw [g] at t
  exact ⟨w,t,e.le.trans l,e.symm ▸ u⟩

end CollatzAnalysis.Survival
