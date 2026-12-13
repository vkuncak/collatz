import Collatz.LandingBalance

/-!
# Odd counts on suffixes of a first return

Fix a first return from $x\in S$ to $y=L(x)\in S$. Every nonempty final
segment of this return has just one positive arrival weight, at $y$. If it has
$j$ steps with $h$ odd inputs, its outgoing reserve is 1 and both its incoming
reserve and total loss are nonnegative. Hence

$$
2h\le j+w(y)+1
$$

(`LandingBalance.suffix_bound`). The same endpoint controls the balance of
**every** suffix, including ones that start outside the section.
-/

namespace Collatz.LandingBalance

/-- Exact balance at any cut, including a cut before the first step. -/
theorem suffix_balance {x i : Nat} (pos : 0 < x) (hit : InS (landing x))
    (lt : i < gap x) :
    2*oddCount (gap x-i) (walk i x) + reserve (walk i x) + losses (gap x-i) (walk i x) =
      (gap x-i) + weight (landing x) + 1 := by
  have join (j : Nat) : walk j (walk i x) = walk (i+j) x := (orbit_add T _ _ _).symm
  have miss (j : Nat) (p : 0 < j) (le : j < gap x-i) : ¬ InS (walk j (walk i x)) := by
    rw [join]
    exact fun h => (gap_spec pos).2.2.2 (i+j) (by omega) (by omega) (.inr h)
  have b := balance (gap x-i) (walk i x)
  rw [weights_last (by omega) miss,join,Nat.add_sub_of_le (by omega),
      show walk (gap x) x = landing x from rfl,reserve_S hit] at b
  exact b

/-- A bound on every nonempty suffix in terms of its length and the
landing weight alone. -/
theorem suffix_bound {x i : Nat} (start : InS x) (hit : InS (landing x))
    (lt : i < gap x) :
    2*oddCount (gap x-i) (walk i x) ≤ (gap x-i) + weight (landing x) + 1 := by
  have := suffix_balance (by unfold InS at start; omega) hit lt
  omega

end Collatz.LandingBalance
