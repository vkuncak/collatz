import Collatz.StreamParityNodes
import Collatz.WinnerWord

/-!
# What survives even a very deep comparison?

The integer score has a finite validity range. For a statement
about arbitrarily long words, define the sieve using the
**exact multipliers** (`Obdd.ExactScreen`). Compare against
every strictly faster arrival with at most $j$ odd steps
and no more odd steps than we used. Reject only for a strict
improvement. This agrees with the integer test for $k<75235$.

The surviving set lies between two sets studied earlier.

* It contains every [winning word](Chapter19.html)
  (`Multiplier.Live`), even if $j$ is allowed to grow.
  Such a word already beats all the permitted rivals at
  every prefix.
* It is contained in the coefficient survivors. A contraction
  lets the empty path win immediately.

For $j=0$ the upper inclusion is equality. At the other
extreme $j\ge k$ we get the unrestricted multiplier test
(`Multiplier.passes`), which permits ties.
-/

namespace Collatz.Obdd

open Competitor DropScan

def ExactScreen (j k x : Nat) := ∀ i, i≤k → ∀ v s, s<i →
    oddCount s v≤min j (oddCount i x) → walk s v=walk i x →
      3^oddCount s v*2^i≤3^oddCount i x*2^s

variable {j k x : Nat}

theorem integer_iff (a : k<75235) : Screen j k x ↔ ExactScreen j k x := by
  constructor
  · intro h i l v s p q e
    exact Nat.le_of_not_gt fun z => (detected (by omega : i<75235)
      (Nat.min_le_right j (oddCount i x))).mpr ⟨v,s,p,q,e,z⟩ (h i l)
  intro h i l
  apply Classical.byContradiction
  intro f
  obtain ⟨v,s,p,q,e,z⟩ := (detected (by omega : i<75235)
    (Nat.min_le_right j (oddCount i x))).mp f
  exact Nat.not_lt_of_ge (h i l v s p q e) z

theorem contains (win : ¬Multiplier.Loss x k) (j : Nat) : ExactScreen j k x := by
  intro i l v s p q e
  exact Nat.le_of_not_gt fun z => Multiplier.no_loss_prefix win l
    ⟨v,s,Nat.le_of_lt p,Nat.le_trans q (Nat.min_le_right ..),e,Or.inl z⟩

theorem contained (w : ExactScreen j k x) : survives k x := by
  rintro ⟨i,l,g⟩
  cases i with
  | zero => simp [oddCount] at g
  | succ i =>
    have e := w _ l (walk (i+1) x) 0 (Nat.succ_pos _) (Nat.zero_le _) rfl
    simp only [oddCount,Nat.pow_zero,Nat.one_mul,Nat.mul_one] at e
    exact Nat.not_lt_of_ge e g

theorem live_word {w : List Bool} (a : Multiplier.Live w) (j : Nat) :
    ExactScreen j w.length (address w) := contains a j

theorem zero_comparison : ExactScreen 0 k x ↔ survives k x := by
  refine ⟨contained,?_⟩
  intro h i l v s _ q _
  have z : oddCount s v=0 := by omega
  rw [z,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (Nat.le_of_not_gt fun g => h ⟨i,l,g⟩)
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

theorem no_rivals (w : List Bool) (m : 2≤w.length) (a : w.length≤447) :
    accepts 0 w=true ↔ Waiting w.length (address w) := by
  rw [at_address,integer_iff (by omega),zero_comparison,waiting m a]

theorem all_rivals (a : k≤j) : ExactScreen j k x ↔ Multiplier.passes x k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro f
    obtain ⟨v,s,p,q,e,z⟩ := (Multiplier.strict_iff ..).mpr f
    have m : s<k := by
      rcases Nat.eq_or_lt_of_le p with rfl|l
      · exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) q)) z)
      exact l
    have u := Pairs.count_bound k x
    exact Nat.not_lt_of_ge (h k (Nat.le_refl _) v s m (by omega) e) z
  intro h i l v s p q e
  exact Nat.le_of_not_gt fun z => (Multiplier.strict_iff x i).mp
    ⟨v,s,Nat.le_of_lt p,Nat.le_trans q (Nat.min_le_right ..),e,z⟩ (h.prefix l)

end Collatz.Obdd
