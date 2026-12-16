import Collatz.StreamCreditTest

/-!
# Where a sixth step matters

Consider the pair
$$
  X=1275+1296u,\qquad V=1007+1024u,\quad u\ge0.
$$
No smaller start can visit $X$ itself, even with
unlimited time. A multiple of three has only the
even parent. But at our fourth step the pair meets
$$
                    T^4(X)=2153+2187u=T^{10}(V).
$$
At most five extra steps would never suffice at this
date. With six extra steps, none of the earlier dates
would work either. Two small inverse trees suffice to
verify these negative assertions forever, since their
periods divide 1296. This example is about the **first
meeting with a smaller start under a deadline**. There
may be many successful pairs if we wait longer.
-/

namespace Collatz.Credit

open Multiplier

instance (d c r x s v : Nat) : Decidable (Ticket d c r x s v) := by
  unfold Ticket Wins Prefer
  infer_instance

theorem triple {v s : Nat} (p : 3∣walk s v) : walk s v≤v := by
  induction s generalizing v with
  | zero => exact Nat.le_refl _
  | succ s ih =>
    change 3∣walk s (T v) at p
    have step : 3∣T v := by
      clear ih
      generalize T v=z at *
      induction s generalizing z with
      | zero => exact p
      | succ s ih =>
        have h := ih (z:=T z) p
        unfold T at h
        split at h <;> omega
    apply Nat.le_trans (ih p)
    unfold T at step ⊢
    split at step <;> split <;> omega

theorem no_direct (u s v : Nat) (e : walk s v=1275+1296*u) : 1275+1296*u≤v := by
  rw [← e]
  exact triple (by omega)

theorem six_instruction : Ticket 4 6 4 1275 10 1007 := by decide +kernel

theorem six_values (u : Nat) :
    0<1007+1024*u ∧ 1007+1024*u<1275+1296*u ∧
    walk 10 (1007+1024*u)=walk 4 (1275+1296*u) ∧
    walk 4 (1275+1296*u)=2153+2187*u := by
  refine ⟨by omega, by omega,?_,?_⟩
  · cases u with
    | zero => decide +kernel
    | succ k => exact (six_instruction.run (Nat.succ_pos k)).2.2
  rw [show 1296*u=2^4*(81*u) by change _=16*(81*u);omega,(walk_lift 4 ..).1,
    show walk 4 1275=2153 by decide +kernel,show 3^oddCount 4 1275=27 by decide +kernel]
  omega

theorem six_first (gap : PowerGap.Separation) (u : Nat) :
    Meeting 4 6 (1275+1296*u) ∧ ¬Meeting 4 5 (1275+1296*u) ∧
    ¬Meeting 3 6 (1275+1296*u) := by
  obtain ⟨p,l,e,_⟩ := six_values u
  refine ⟨⟨_,10,p,l,by decide,e⟩,?_,?_⟩
  · rw [show 1296*u=stride 4 3*(3*u) from by change _=432*(3*u);omega,
      high_copies gap (show Matched 5 3 from by decide) (by decide),
      ← test_spec (by decide)]
    decide +kernel
  rw [show 1296*u=stride 3 4*(2*u) from by change _=648*(2*u);omega,
    high_copies gap (show Matched 6 4 from by decide) (by decide),
    ← test_spec (by decide)]
  decide +kernel

/-!
## Exercise 88.1

**Statement.** How can we see that no meeting in the example is
possible at date two with four extra steps, without
building either a new program or another inverse tree?

<details class="proof" markdown="1">
<summary>Solution</summary>

The rival would reach our second height within six
steps. It could continue two steps to our fourth height
in at most eight, contradicting the lower bound of ten
(`Credit.Meeting.later` and `Credit.six_first`).

</details>
-/

end Collatz.Credit
