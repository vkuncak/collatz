import Collatz.RivalRange

/-!
# A smaller exact test

The [word test](results.html#r-prefix-bounded) asks if a rival reaches
the same target by our deadline with a larger multiplier or
an equal multiplier and a smaller start. Such a defeat is
called a loss (`Multiplier.Loss`). The original decision
procedure (`Multiplier.rejected`) tested a full binary period
of $2^n$ starts. At depth 58 that is too much.

It suffices to test the short list in the last lesson.
If the profile beats the path from $x$, **any** maximizing
rival demonstrates the loss. If the multipliers tie, a smaller
start beating $x$ is itself a maximizer. In both cases the
list contains a witness. It need not contain every path
beating $x$.

We also need a way to choose a maximizing path that passes
the test at its own arrival time. Start with any path
giving the profile. Among the paths that reach its target
by its own deadline, choose one that wins
(`Multiplier.choose_score`). This replacement is still in
time for the original comparison, so it must still attain
the original maximum.
-/

namespace Collatz.Multiplier

open FirstRows

theorem profile_winner (n y : Nat) :
    ∃ v s, AtProfile n y v s ∧ ¬Loss v s := by
  obtain ⟨u,j,l,e,p⟩ := profile_attained n y
  obtain ⟨v,s,b,_,f,g,w⟩ := choose_score u j
  have m := Nat.le_trans b l
  refine ⟨v,s,⟨m,f.trans e,?_⟩,w⟩
  apply Nat.le_antisymm
  · rw [Nat.mul_comm (2^n),Nat.mul_comm (2^s),← f.trans e]
    exact profile_dom m
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  calc
    _ = 2^s*(2^n*3^oddCount j u) := by rw [p];ac_rfl
    _ = 2^n*(3^oddCount j u*2^s) := by ac_rfl
    _ ≤ 2^n*(3^oddCount s v*2^j) := Nat.mul_le_mul_left _ g
    _ = _ := by ac_rfl

theorem small_loss (x n : Nat) :
    Loss x n ↔ ∃ v, v≤rowCap x n ∧ ∃ s, s≤n ∧ walk s v=walk n x ∧ Wins v s x n := by
  rw [loss_iff_deadline]
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le (profile_ge x n) with p|p
    · obtain ⟨v,s,l,e,w⟩ := h
      have a := profile_dom (x:=v) l
      rw [e,← p] at a
      have b : AtProfile n (walk n x) v s := by
        refine ⟨l,e,?_⟩
        rw [← p,Nat.mul_comm (2^n),Nat.mul_comm (2^s)]
        unfold Wins Prefer at w
        omega
      exact ⟨v,b.small,s,l,e,w⟩
    obtain ⟨v,s,l,e,q⟩ := profile_attained n (walk n x)
    have a : AtProfile n (walk n x) v s := ⟨l,e,q⟩
    refine ⟨v,a.small,s,l,e,Or.inl ?_⟩
    rw [Nat.mul_comm _ (2^n),q,Nat.mul_comm _ (2^s)]
    exact Nat.mul_lt_mul_of_pos_left p (Nat.two_pow_pos _)
  rintro ⟨v,_,s,h⟩
  exact ⟨v,s,h⟩

/-!
## An executable test at depth 58

We try all indicated starts and all arrival times up to $n$
(`Multiplier.smallRejected`). The old test first reduces $x$
modulo $2^n$. The new test can take the actual $x$ or this
remainder. For a fixed small $x$ the list has at most
$x+\lfloor n/3\rfloor+1$ entries, and it is also bounded by
a constant independent of $n$. Each candidate still needs
a trajectory comparison. These are bounds on the number
of candidates, with no unit-cost assumption for arithmetic.

## Exercise 24.1

**Statement.** Try $x=27$ at times 58 and 59. The targets
are 46 and 23, with 37 rises in each case. How many starts
does the new test allow? Why did [Chapter 23](results.html#r-screen-rivals)
check an even shorter list at depth 58?

<details class="proof" markdown="1">
<summary>Solution</summary>

We have $27+\lfloor37/3\rfloor=39$. This allows 40 starts,
including zero. At time 59 the endpoint bound cuts the
list to the 24 starts through 23. The earlier check used
an explicit multiplier from the path of 31. It reduced
the first list to 34 starts and determined the earlier
ratio as well. The new test needs no suggested rival.

</details>
-/

def smallRejected (x n : Nat) :=
  ∃ v : Fin (rowCap x n+1), ∃ s : Fin (n+1),
    walk s.val v.val=walk n x ∧ Wins v.val s.val x n

instance (x n : Nat) : Decidable (smallRejected x n) := by
  unfold smallRejected Wins Prefer
  infer_instance

theorem smallRejected_iff (x n : Nat) : smallRejected x n ↔ Loss x n := by
  rw [small_loss]
  constructor
  · rintro ⟨v,s,h⟩
    exact ⟨v.val,Nat.le_of_lt_succ v.isLt,s.val,Nat.le_of_lt_succ s.isLt,h⟩
  rintro ⟨v,b,s,l,h⟩
  exact ⟨⟨v,Nat.lt_succ_of_le b⟩,⟨s,Nat.lt_succ_of_le l⟩,h⟩

theorem same_rejection (x n : Nat) : smallRejected x n ↔ rejected x n := by
  rw [smallRejected_iff, rejected_iff_loss]

theorem small_test27 :
    rowCap 27 58=39 ∧ rowCap 27 59=23 ∧
    ¬smallRejected 27 58 ∧ smallRejected 27 59 := by
  decide +kernel

theorem small_bits (x n : Nat) : smallRejected (x%2^n) n ↔ rejected x n := by
  rw [smallRejected_iff, rejected_iff_loss, ← loss_word]

end Collatz.Multiplier
