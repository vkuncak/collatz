import Collatz.InverseCertificate

/-!
# An eighth odd step makes a difference

At $x=81691$ the [initial test](results.html#r-rival-interval)
with eight odd steps finds no smaller predecessor. At
time 20 we have $y=124211$, $h=13$ and score 28695.
Seven odd steps give at most 27767 on a rival. Eight
give 32264. We even know the difference in the required
score for the entire block (`Competitor.separation`).

## Exercise 56.1

**Statement.** Extend the meeting to every start
$81691+2^{20}m$, for arbitrary $m\ge0$. Why are eight
odd steps still enough to reject the whole family,
whereas seven miss it on the first 20 steps?

<details class="proof" markdown="1">
<summary>Solution</summary>

The new destination is $124211+3^{13}m$. Add
$2^{12}3^5m$ to 77543. The second route has eight
odd steps, so the two displacements at the destination
are equal. We have $2^{12}3^5<2^{20}$, hence the new
rival is still smaller. The required scores for the
entire block are unchanged by the binary period
(`Competitor.merger`).

</details>
-/

namespace Collatz.Competitor

theorem at_twenty :
    walk 20 81691=124211 ∧ oddCount 20 81691=13 ∧
    walk 12 77543=124211 ∧ oddCount 12 77543=8 := by decide +kernel

set_option maxRecDepth 4096 in
theorem separation :
    reward 8 81691=0 ∧ reward 7 124211=27767 ∧ reward 8 124211=32264 ∧
    demand 7 20 81691=0 ∧ demand 8 20 81691=3569 := by decide +kernel

theorem merger (m : Nat) :
    walk 20 (81691+2^20*m)=walk 12 (77543+2^12*(3^5*m)) ∧
    77543+2^12*(3^5*m)<81691+2^20*m ∧
    demand 7 20 (81691+2^20*m)=0 ∧ demand 8 20 (81691+2^20*m)=3569 := by
  have r : (81691+2^20*m)%2^20 = 81691%2^20 := Nat.add_mul_mod_self_left ..
  rw [(walk_lift ..).1,(walk_lift 12 ..).1,at_twenty.1,at_twenty.2.1,
    at_twenty.2.2.1,at_twenty.2.2.2,binary 7 r,binary 8 r]
  have h := separation.2.2.2
  omega

end Collatz.Competitor
