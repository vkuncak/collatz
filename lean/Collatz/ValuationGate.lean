import Collatz.StripOne

/-!
# An exclusion at every height on a least-source path

Let $n$ be the least source of a positive output after $k$ records
(`Record.K`). Follow its shortcut walk from $9n-1$ up to that record. Once an
even input has occurred, the value $v$ at balance $h$ must satisfy
$3^{h+2}\nmid v+1$ (`Record.K.valuation_gate`).

The exponent is at least 1 by the lower bound $h\ge-1$ from Chapter 8. A
violation would provide a competing initial segment leading to the same
target. This is a restriction at every eligible time, including times between
records.
-/

namespace Collatz.Record

/-- A section visit of balance b synchronizes with any source realizing
that point at its b-th record. Earlier overshoots of b are harmless. -/
theorem prefix_meeting {k n m t b : Nat} (hn : 0 < n) (p : 0 < orbit step k n)
    (hm : 0 < orbit step b m) (le : t ≤ clock (Nine.point n) k)
    (bal : excess t (Nine.point n) = (b : Int))
    (at_m : walk t (Nine.point n) = Nine.point (orbit step b m)) :
    orbit step k m = orbit step k n := by
  obtain ⟨finish,before⟩ := positive_clock hn p
  have bk : b ≤ k := by
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · have := (before _ lt).2; omega
    rw [eq] at bal; omega
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq,excess_add,at_m,bal] at finish
  have base := Nine.point_eq hm
  have clk : clock (Nine.point (orbit step b m)) (k-b) = d := by
    apply finite_clock_eq (by omega) (by omega)
    intro j hj
    have h := before (t+j) (by omega)
    rw [excess_add,show walk (t+j) (Nine.point n) = walk j (walk t (Nine.point n))
      from orbit_add T _ _ _,at_m,bal] at h
    exact ⟨h.1,by omega⟩
  have meet : Nine.point (orbit step k n) = Nine.point (orbit step (k-b) (orbit step b m)) := by
    rw [point_orbit,point_orbit,← clock_walk,← clock_walk,eq,clk,
      show walk (t+d) (Nine.point n) = walk d (walk t (Nine.point n))
        from orbit_add T _ _ _,at_m]
  rw [← orbit_add,Nat.add_sub_of_le bk] at meet
  rw [← Nine.index_point (orbit step k m),← meet,Nine.index_point]

private theorem direct_smaller {n t b u : Nat} (hn : 0 < n) (hu : 0 < u)
    (finish : walk t (Nine.point n)+1 = 9*(3^b*u))
    (bal : excess t (Nine.point n) = (b : Int))
    (ev : oddCount t (Nine.point n) < t) : 2^b*u < n := by
  have start := Nine.point_eq hn
  have unit : Nine.point n%3 ≠ 0 := by omega
  have raw := unit_bound (t := t) unit (by omega)
  let e := t - oddCount t (Nine.point n)
  unfold excess at bal
  have pos : 0 < e := by unfold e; omega
  have len : t = b+2*e := by unfold e; omega
  have num : oddCount t (Nine.point n) = b+e := by unfold e; omega
  have factor : 0 < 12^b*9*u :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)) hu
  have bad := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left (a := 36) (b := 44) (by decide) (Nat.ne_of_gt pos)) factor
  apply Nat.lt_of_not_ge
  intro le
  apply Nat.not_le_of_gt bad
  calc
    _ = 4^(oddCount t (Nine.point n))*11^e*(walk t (Nine.point n)+1) := by
      rw [num,finish,Nat.pow_add,show 44 = 4*11 by decide,Nat.mul_pow,
          show 12 = 4*3 by decide,Nat.mul_pow]
      ac_rfl
    _ ≤ 6^t*(Nine.point n+1) := raw
    _ ≤ 6^t*(9*(2^b*u)) := by rw [start]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
    _ = _ := by
      rw [len,Nat.pow_add,Nat.pow_mul,show 12 = 6*2 by decide,Nat.mul_pow,
        show 6^2 = 36 by decide]
      ac_rfl

theorem K.no_direct {n k b t : Nat} (h : K k n) (le : t ≤ clock (Nine.point n) k)
    (bal : excess t (Nine.point n) = (b : Int))
    (ev : oddCount t (Nine.point n) < t) :
    ¬ 3^(b+2) ∣ walk t (Nine.point n)+1 := by
  rintro ⟨u,eq⟩
  rw [Nat.pow_add,show 3^2 = 9 by decide,Nat.mul_comm (3^b) 9,Nat.mul_assoc] at eq
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro e; rw [e,Nat.mul_zero] at eq; omega
  have smaller := direct_smaller h.pos hu eq bal ev
  have target : 0 < orbit step b (2^b*u) := by
    rw [orbit_step_pow]; exact Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have point := Nine.point_eq target
  rw [← orbit_step_pow] at eq
  exact h.2 _ smaller (prefix_meeting h.pos h.1 target le bal (by omega))

/-- Equivalently v₃(x+1) ≤ balance+1 at every prefix with at least
one even input, including the lowest possible balance of minus one. -/
theorem K.valuation_gate {n k t : Nat} (h : K k n)
    (le : t ≤ clock (Nine.point n) k)
    (ev : oddCount t (Nine.point n) < t) :
    ¬ 3^(excess t (Nine.point n)+2).toNat ∣ walk t (Nine.point n)+1 := by
  have low := h.strip_one le
  by_cases dip : excess t (Nine.point n) = -1
  · rw [dip]
    intro dvd
    change 3 ∣ walk t (Nine.point n)+1 at dvd
    have ht : t+1 ≤ clock (Nine.point n) k := by
      have := (positive_clock h.pos h.1).1
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · omega
      rw [eq] at dip; omega
    have next := h.strip_one ht
    have e := excess_succ t (Nine.point n)
    apply h.no_balanced (t := t+1) (by omega) ht (by omega)
    rw [show walk (t+1) (Nine.point n) = T (walk t (Nine.point n))
        from orbit_succ T _ _, T]
    split <;> omega
  let b := (excess t (Nine.point n)).toNat
  have eq : excess t (Nine.point n) = (b : Int) := by unfold b; omega
  rw [show (excess t (Nine.point n)+2).toNat = b+2 by omega]
  exact h.no_direct le eq ev

end Collatz.Record
