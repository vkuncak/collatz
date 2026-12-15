import Collatz.OverflowPiece

/-!
# One factor per overflow

Multiply the bounds for consecutive pieces
(`Overflow.join`). For any machine path starting in
the lower half and **ending on an overflow**, the
actual endpoint is less than
$$
               (10/11)^q (3^h/2^t)x,
$$
where $q$ counts overflows (`Overflow.to_overflow`).
The last-step condition avoids an unpaid final stretch.

A cycle with $q>0$ can always be read starting just
after an overflow. It then ends on that same overflow.
Rotation preserves both counts (`Overflow.rotated`).
Cancel the common start and endpoint to obtain
$$
                    3^h/2^t>(11/10)^q .
$$
The statement `Overflow.lap_gain` uses the exact-piece
hypothesis from above. It works for any period. A
cycle without overflows has multiplier below one and
follows exact $T$ (`Overflow.no_loss`).
For consequences on the **exact** trajectory see
[Chapter 53](Chapter53.html).
-/

namespace Collatz.Overflow

open Wrap

theorem join {b i j x : Nat} (a : Gain b i x)
    (d : Gain b j (orbit (machine b) i x)) : Gain b (i+j) x := by
  let y := orbit (machine b) i x
  let A := 11^count b i x*2^i
  let B := 10^count b i x*3^odds (b+1) i x
  let C := 11^count b j y*2^j
  let D := 10^count b j y*3^odds (b+1) j y
  change A*y < B*x at a
  change C*orbit (machine b) j y < D*y at d
  have p : 0 < D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  unfold Gain
  rw [count_add,odds_add,orbit_add,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  calc
    _ = A * (C * orbit (machine b) j y) := by unfold A C y; ac_rfl
    _ ≤ A * (D*y) := Nat.mul_le_mul_left _ (Nat.le_of_lt d)
    _ = D*(A*y) := Nat.mul_left_comm _ _ _
    _ < D*(B*x) := Nat.mul_lt_mul_of_pos_left a p
    _ = _ := by unfold D B y machine; ac_rfl

theorem earliest {b t x : Nat} (h : ∃ i < t, 2^b ≤ T (orbit (machine b) i x)) :
    ∃ i < t, 2^b ≤ T (orbit (machine b) i x) ∧
      ∀ j < i, T (orbit (machine b) j x) < 2^b := by
  induction t with
  | zero => obtain ⟨i,l,_⟩ := h;omega
  | succ t ih =>
    by_cases e : ∃ i < t, 2^b ≤ T (orbit (machine b) i x)
    · obtain ⟨i,l,a,d⟩ := ih e
      exact ⟨i,by omega,a,d⟩
    obtain ⟨i,l,a⟩ := h
    have r : i=t := by
      by_cases p : i<t
      · exact False.elim (e ⟨i,p,a⟩)
      omega
    subst i
    exact ⟨t,by omega,a,fun j u => Nat.lt_of_not_ge fun d => e ⟨j,u,d⟩⟩

theorem to_overflow {b t x : Nat} (small : SmallError b) (size : x < 2^b)
    (last : 2^b ≤ T (orbit (machine b) t x)) :
    Gain b (t+1) x := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    obtain ⟨i,l,h,clean⟩ := earliest (t:=t+1) (x:=x) (b:=b) ⟨t,by omega,last⟩
    have a := one b small size clean h
    by_cases e : i=t
    · exact e ▸ a
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ t by omega)
    rw [orbit_add] at last
    have p : orbit (machine b) (i+1) x < 2^b := by rw [orbit_succ];exact lower
    rw [Nat.add_assoc]
    exact join a (ih j (by omega) p last)

theorem rotated {b p x : Nat} (lap : orbit (machine b) p x = x) (i : Nat) :
    let y := orbit (machine b) i x
    orbit (machine b) p y = y ∧ odds (b+1) p y = odds (b+1) p x ∧
      count b p y = count b p x := by
  have a := odds_add (b+1) i p x
  have d := count_add b i p x
  change orbit (step (b+1)) p x = x at lap
  rw [Nat.add_comm i p,odds_add,lap] at a
  rw [Nat.add_comm i p,count_add,lap] at d
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [orbit_comm,lap]
  · unfold machine; omega
  omega

theorem lap_gain {b p x : Nat} (small : SmallError b) (pos : 0<p)
    (lap : orbit (machine b) p x = x)
    (loss : ∃ i < p, 2^b ≤ T (orbit (machine b) i x)) :
    11^count b p x*2^p < 10^count b p x*3^odds (b+1) p x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨i,_,d⟩ := loss
  let y := orbit (machine b) (i+1) x
  have size : y < 2^b := by unfold y; rw [orbit_succ];exact lower
  have last : 2^b ≤ T (orbit (machine b) n y) := by
    unfold y
    rw [← orbit_add,show i+1+n = n+1+i by omega,orbit_add,lap]
    exact d
  have h := to_overflow small size last
  have ⟨a,c,r⟩ := rotated lap (i+1)
  unfold Gain y at h
  rw [a,c,r] at h
  exact Nat.lt_of_mul_lt_mul_right h

end Collatz.Overflow
