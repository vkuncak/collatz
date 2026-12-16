import Collatz.StreamFirstClass

/-!
# One set of dates, two very different questions

There are arbitrarily late even squares and odd squares.
If we check for a visit at square dates, we therefore
accept every start that ever reaches 1. But there are
also arbitrarily large gaps between squares. Requiring
the **first** visit to be at a square date gives a
nonregular language (`Basin.square_dates`).
-/

namespace Collatz.Basin

def SquareDate (t : Nat) := ∃ n, t=n*n

theorem next_square (n : Nat) (p : 0<n) : ¬SquareDate (n*n+1) := by
  rintro ⟨m,e⟩
  rcases Nat.le_total m n with h|h
  · have := Nat.mul_le_mul h h
    omega
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · omega
  have v := Nat.mul_le_mul l l
  rw [Nat.succ_mul n,Nat.mul_succ] at v
  omega

theorem square_dates :
    VisitOn SquareDate=reaches ∧ ¬Regular (FirstOn 1 SquareDate) := by
  have even : Often SquareDate 0 := by
    intro N
    have l := Nat.le_mul_of_pos_left (N+1) (by omega : 0<N+1)
    refine ⟨2*((N+1)*(N+1)),by omega,2*(N+1),?_⟩
    rw [Nat.mul_mul_mul_comm 2 (N+1),← Nat.mul_assoc]
    omega
  have odd : Often SquareDate 1 := by
    intro N
    refine ⟨2*(N*N)+2*N,by omega,2*N+1,?_⟩
    rw [Nat.add_mul,Nat.mul_add (2*N),Nat.mul_mul_mul_comm 2 N]
    omega
  refine ⟨both_dates even odd,?_⟩
  rw [first_dates]
  rintro (⟨L,no⟩|⟨⟨L,yes⟩,_⟩)
  · obtain ⟨j,l,p⟩ := even L
    exact no _ (by omega) p
  · have k := Nat.le_mul_of_pos_left (L+1) (by omega : 0<L+1)
    exact next_square (L+1) (by omega) (yes _ (by omega))

/-!
## Exercise 83.1

**Statement.** Consider the set of starts reaching 1
for the first time at or after date 100. Must it be
nonregular?

<details class="proof" markdown="1">
<summary>Solution</summary>

The set of permitted dates is cofinite. Only starts
reaching 1 before 100 have been removed from the basin.
They all lie at or below $2^{99}$. The remaining language
is regular exactly when Collatz holds, by `Basin.first_dates`.
All zero paddings of each removed integer must be removed
together.

</details>
-/

end Collatz.Basin
