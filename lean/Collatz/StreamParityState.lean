import Collatz.StreamLevel

/-!
# A count is already a state if the input gives the parities

We can use the count as a representation for a different reader.
Supply the **parity of the next orbit value** at each step,
instead of the next bit of the starting integer. A common word
of $r$ such parities can be specified by any integer $z$ realizing
it. Every parity word occurs by the [address theorem](Chapter50.html).
Then `Survival.Safe` uses the same $z$ for both prefixes.

Two valid initial states with the same count agree on **every**
common parity continuation. Indeed the profile covers every
comparison that any of its prefixes can make. Conversely equality
on all continuations implies equal counts. For the next parity
we either reject immediately or know the new count at horizon
$r-1$. Thus we have an exact state description.

This change of input matters. The parity of $3^h u+c$ involves
both the next ordinary bit of $u$ and the low carry digit.
-/

namespace Collatz.Survival

variable {d h e g r : Nat}

theorem Weaker.keeps (p : Weaker r d h e g) (z : Nat) (hit : Safe r d h z) :
    Safe r e g z := fun i l => p i l (oddCount i z) (Pairs.count_bound _ _) (hit i l)

theorem parity_iff (ok : Good d h) (valid : Good e g) :
    number r d h=number r e g ↔
      ∀ z, z<2^r → (Safe r d h z ↔ Safe r e g z) := by
  constructor
  · intro same
    obtain ⟨p,q⟩ := (profile_iff ok valid).mp same
    exact fun z _ => ⟨p.keeps z,q.keeps z⟩
  · intro same
    rw [← count_eq r d h 1 0 rfl,← count_eq r e g 1 0 rfl,count,count]
    apply List.countP_congr
    intro z mem
    simp only [Nat.one_mul,Nat.add_zero,spec]
    exact same z (List.mem_range.mp mem)

theorem child_count (ok : Good d h) (valid : Good e g)
    (same : number (r+1) d h=number (r+1) e g) {b : Nat} (digit : b≤1) :
    number r (d+1) (h+b)=number r (e+1) (g+b) := by
  obtain ⟨p,q⟩ := (profile_iff ok valid).mp same
  exact Nat.le_antisymm (p.next digit).le (q.next digit).le

end Collatz.Survival
