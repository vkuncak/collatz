import Collatz.SmallRivals

/-!
# Test one copy without building the table

Fix $x<2^n$ and $j<M$. The table contains $M2^n$ starts.
How many of them must we actually run to decide whether
$x+2^n j$ gets to its endpoint first (`Multiplier.FirstCopy`)?

1. Check $x$ for a loss with the preceding test. A loss
   rules out every copy at that depth.
2. Check whether the earlier profile is too large. The target
   for the **search** is still $Y=T^n(x)$. The **comparison**
   uses the shifted height $y=Y+3^{h_n(x)}j$.

An earlier rival $v$ visiting $Y$ at $s<n$ rules out the copy
in the second test precisely when
$$
           2^s y < M 2^n 3^{h_s(v)} .
$$
If the best earlier arrival rules it out, it is enough to
find one such witness (`Multiplier.earlierTooLarge`). Conversely
every such witness gives a lower bound for the earlier profile. Equality
leaves the copy in the race. At step 58 in the nine-period
example, after dividing by $2^s$ the left side for the
best earlier rival is larger by 46.

Each list depends on $x,n$ alone. Increasing $M$ or $j$
changes the arithmetic but adds no new paths to check.
When $n=0$ there is no strictly earlier arrival.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x n M j y : Nat}

def earlierTooLarge (x n M y : Nat) :=
  ∃ v : Fin (rowCap (T x) (n-1)+1), ∃ s : Fin n,
    walk s.val v.val=walk n x ∧ 2^s.val*y<M*(2^n*3^oddCount s.val v.val)

instance (x n M y : Nat) : Decidable (earlierTooLarge x n M y) := by
  unfold earlierTooLarge
  infer_instance

theorem earlierTooLarge_iff :
    earlierTooLarge x n M y ↔ y<M*previous n (walk n x) := by
  constructor
  · rintro ⟨v,s,e,a⟩
    have h := Nat.lt_of_lt_of_le a (Nat.mul_le_mul_left M (before_bound s.isLt e))
    rw [Nat.mul_left_comm M] at h
    exact Nat.lt_of_mul_lt_mul_left h
  intro h
  cases n with
  | zero => simp [previous] at h
  | succ n =>
    obtain ⟨v,s,b⟩ := has_earlier (show 0<n+1 by omega) x
    refine ⟨⟨v,Nat.lt_succ_of_le b.bound⟩,⟨s,b.1⟩,b.2.1,?_⟩
    dsimp
    rw [b.2.2,Nat.mul_left_comm M]
    exact Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos s)

def testCopy (x n M j : Nat) :=
  ¬smallRejected x n ∧ ¬earlierTooLarge x n M (walk n x+3^oddCount n x*j)

instance (x n M j : Nat) : Decidable (testCopy x n M j) := by
  unfold testCopy
  infer_instance

theorem testCopy_iff (u : x<2^n) (l : j<M) :
    testCopy x n M j ↔ FirstCopy x n M j := by
  rw [testCopy,smallRejected_iff,earlierTooLarge_iff,Nat.not_lt]
  by_cases p : Loss x n
  · simp [p,lost_copy p (Nat.le_refl n) (M:=M) (j:=j)]
  rw [FirstCopy,earlier_grid p u l,and_iff_right p]

/-!
## Exercise 24.2

**Statement.** For $x=27$, $n=58$, $M=9$, $j=8$, how many
pairs of starts and times occur in the two searches
(`Multiplier.testCopy`)? The first step goes to 41. From
there the endpoint 46 takes 57 steps with 36 rises.

<details class="proof" markdown="1">
<summary>Solution</summary>

The first list uses $40\cdot59$ pairs. For the second
take the smaller of 46 and $41+36/3=53$, since the
bound independent of time is much larger. We have 47
starts and 58 time choices. Thus there are at most
$2360+2726=5086$ pairs for a table with $9\cdot2^{58}$
rows. The computation can stop sooner on finding a witness.

</details>

The kernel checks the positive answer for nine periods,
the negative answer for eight and the failure at step 59.
This uses the generic procedure without a proposed multiplier.
The special [51-depth certificate](results.html#r-copies-27)
settles all the period counts at once.

**Open question** A fixed list of starts gives only finitely
many possible competitors. Can we bound how many times the
best earlier ratio changes before the word loses? Knowing
that count would still leave the date of the last change open.
-/

theorem tested_copy :
    testCopy 27 58 9 8 ∧ ¬testCopy 27 58 8 7 ∧ ¬testCopy 27 59 9 8 := by
  decide +kernel

end Collatz.Multiplier
