import Collatz.StreamStairs

/-!
# Chapter overview

We return to a circuit fed with the low binary digits of the
**starting integer**. Fix a deadline $k$. Does the orbit avoid
a coefficient contraction at every step through $k$? For starts
at least $2^k$ this is exactly the question of avoiding any
actual drop by then, by [Chapter 70](Chapter70.html).

[Chapter 75](Chapter75.html) found a sufficient state for
counting successful continuations (`Survival.number`). It was
also sufficient if the future inputs were **orbit parities**.
For ordinary binary input, different carries can change which
continuations survive. We find the least information a machine
must remember (`Survival.state`). Two prefixes may share a state
exactly when every continuation of the remaining length gives
the same answer (`Survival.query`).
-/

/-!
# What is the last bit that can matter?

For $k>0$ choose $H$ and $s$ by
$$
         3^H<2^k\le3^{H+1},\qquad
         2^{s-1}\le3^H<2^s.
$$
The last possible first contraction through $k$ is $s$, which
is either $k$ or $k-1$. At time $s$ a surviving path already
has at least $H+1$ rises, enough for the full horizon. Conversely
we can arrange $H$ rises first, then falls until $s$, and get
the first contraction at $s$.

This is a use of the [possible dates](Chapter49.html) in the
logic of a circuit. When $s=k-1$ we can omit a wire in the
whole-input version and stop a streaming check one bit early.
For instance $k=4$ gives $H=2$, $s=4$ while $k=5$ gives
$H=3$, $s=5$. A first saving occurs at $k=2$, with $s=1$.
-/

namespace Collatz.Survival

structure Date (k H s : Nat) : Prop where
  low : 3^H<2^k
  high : 2^k≤3^(H+1)
  start : 2^(s-1)≤3^H
  stop : 3^H<2^s

variable {d h k H s r z : Nat}

theorem Date.dates (a : Date k H s) : 0<s ∧ s≤k ∧ k≤s+1 := by
  have p : 0<s := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) a.stop)
  have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt a.start a.low)
  have t : 2^k<2^(s+2) := by
    have h := a.high
    have v := a.stop
    rw [Nat.pow_succ] at h
    rw [Nat.pow_add]
    omega
  have u := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp t
  omega

theorem cut (a : Date k H s) (l : d≤k) :
    Safe (k-d) d h z ↔ Safe (s-d) d h z := by
  have dates := a.dates
  constructor
  · exact fun f i u => f i (by omega)
  intro f i u
  by_cases early : i≤s-d
  · exact f i early
  have first : 2^s≤3^(h+oddCount (s-d) z) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (f _ (Nat.le_refl _))
  have more : H<h+oddCount (s-d) z := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp
    (Nat.lt_of_lt_of_le a.stop first)
  have inc : oddCount (s-d) z≤oddCount i z := by
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge early)
    rw [e,oddCount_add]
    omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : d+i≤k))
    (Nat.le_trans a.high (Nat.pow_le_pow_right (by decide) (by omega)))

end Collatz.Survival
