import Collatz.OverflowJoin

/-!
# Reading the sign at other widths

The crucial hypothesis `Digit.Faithful` says that a
contracting machine lap follows the exact map. The
[estimate per overflow](results.html#r-overflow-count)
gives it whenever the exact piece before a first
crossing has correction below $30/11$
(`Overflow.faithful`). This includes **every $b\ge62$**
with machine width $b+1$.

Thus for $2^b\le x<2^{b+1+k}$ the exact trajectory
sets bit $b$ by step $k+2^{b+1}$ (`Overflow.column`).
Also, for every time $n$, the trajectory from time $n$
onward reaches at least $2^b$ exactly when it shows a
one in this column at or after $n$ (`Overflow.tail`).
We do not have to decide whether it converges.
-/

namespace Collatz.Overflow

open Wrap

theorem hit_iff (b p x : Nat) :
    0 < count b p x ↔ ∃ i < p, 2^b ≤ T (orbit (machine b) i x) := by
  constructor
  · intro pos
    apply Classical.byContradiction
    intro no
    have f (i : Nat) (l : i < p) : T (orbit (machine b) i x) < 2^b :=
      Nat.lt_of_not_ge fun a => no ⟨i,l,a⟩
    have := (inside f).2.2
    omega
  rintro ⟨i,l,h⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ p by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  rw [count_add,count,lost,ite_eq_right (by omega)]
  omega

theorem no_loss {b p x : Nat} (pos : 0<p) (lap : orbit (machine b) p x = x)
    (zero : count b p x = 0) :
    3^odds (b+1) p x < 2^p ∧ ∀ i, orbit (machine b) i x = walk i x := by
  have clean (j : Nat) : T (orbit (machine b) j x) < 2^b := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases a : j<p
      · apply Nat.lt_of_not_ge
        intro h
        have := (hit_iff b p x).mpr ⟨j,a,h⟩
        omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
      rw [orbit_add,lap]
      exact ih k (by omega)
  have a (i : Nat) := inside (n:=i) (fun j _ => clean j)
  refine ⟨?_,fun i => (a i).1⟩
  rw [(a p).2.1]
  exact Multiplier.cycle_multiplier pos ((a p).1.symm.trans lap)

theorem dichotomy {b p x : Nat} (small : SmallError b) (pos : 0<p)
    (lap : orbit (machine b) p x = x) :
    (count b p x = 0 ∧ 3^odds (b+1) p x < 2^p ∧ ∀ i, orbit (machine b) i x = walk i x) ∨
    (0 < count b p x ∧ 11^count b p x*2^p < 10^count b p x*3^odds (b+1) p x) := by
  by_cases z : count b p x = 0
  · exact .inl ⟨z,no_loss pos lap z⟩
  have h : 0 < count b p x := by omega
  exact .inr ⟨h,lap_gain small pos lap ((hit_iff b p x).mp h)⟩

theorem faithful {b : Nat} (small : SmallError b) : Digit.Faithful b := by
  intro x p pos lap low
  rcases dichotomy small pos lap with ⟨_,_,walks⟩|⟨_,a⟩
  · exact walks
  have e := Nat.mul_le_mul (Nat.pow_le_pow_left (show 10≤11 by decide) (count b p x))
    (Nat.le_of_lt low)
  exact False.elim (Nat.not_lt_of_ge e a)

theorem column {b k x : Nat} (small : SmallError b) (hi : 2^b ≤ x)
    (size : x < 2^(b+1+k)) :
    ∃ i ≤ k+2^(b+1), Digit.bit b (walk i x) = 1 :=
  Digit.high_hit (faithful small) hi size

theorem tail {b : Nat} (small : SmallError b) (x n : Nat) :
    (∃ t ≥ n, 2^b ≤ walk t x) ↔ ∃ i ≥ n, Digit.bit b (walk i x) = 1 := by
  have h := Digit.seen_below (x:=walk n x) (faithful small)
  simp only [walk,← orbit_add] at h
  constructor
  · rintro ⟨t,ge,hit⟩
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ge
    obtain ⟨i,p⟩ := h.mp ⟨a,hit⟩
    exact ⟨n+i,by omega,p⟩
  rintro ⟨t,ge,hit⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ge
  obtain ⟨i,p⟩ := h.mpr ⟨a,hit⟩
  exact ⟨n+i,by omega,p⟩

end Collatz.Overflow
