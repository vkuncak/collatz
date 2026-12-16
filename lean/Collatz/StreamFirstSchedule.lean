import Collatz.StreamFirstVisit

/-!
# Why a repeating pattern is impossible

Suppose date membership has period $m$ from $L$ on and
$x>2^{L+m}y$. No visit can have occurred through $L+m$.
Taking $m$ steps either leaves us with no visit at all or
reduces the first visit time by exactly $m$, with no change
to membership of its date in $A$.

Consequently the test on starts is invariant under $m$ steps
outside a finite set. If the language is regular we can apply
`Basin.TailStep.units`. When $y$ is prime to three so is
every $2^j y$. Hence the answer at $2^j y$ must be constant
for all large $j$. **The permitted dates are finite or
cofinite** (`Basin.dates_constant`).
-/

namespace Collatz.Basin

open TwoBases

variable {A : Question} {y m L x t : Nat}

theorem late_start (high : 2^L*y<x) (e : walk t x=y) : L<t := by
  apply Nat.lt_of_not_ge
  intro b
  exact Nat.not_le_of_gt high (Nat.le_trans (start_bound e)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b)))

theorem first_shift (high : 2^m*y<x) :
    FirstVisit y (m+t) x ↔ FirstVisit y t (walk m x) := by
  have add (i : Nat) : walk (m+i) x=walk i (walk m x) := orbit_add ..
  constructor
  · rintro ⟨e,h⟩
    exact ⟨(add t).symm.trans e,fun i l k => h (m+i) (by omega) ((add i).trans k)⟩
  · rintro ⟨e,h⟩
    refine ⟨(add t).trans e,fun i l k => ?_⟩
    have b := late_start high k
    exact h (i-m) (by omega) (by rw [← add,show m+(i-m)=i by omega];exact k)

theorem timed_step (e : Eventual A) (y : Nat) :
    ∃ m L, TailStep (FirstOn y A) m L := by
  obtain ⟨m,L,p,h⟩ := e
  refine ⟨m,2^(m+L)*y+1,p,fun x high => ?_⟩
  have a : 2^m*y<x := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m L))) high
  constructor
  · rintro ⟨t,v,b⟩
    have r := (first_shift a).mpr b
    have l := late_start high r.1
    exact ⟨m+t,by rw [Nat.add_comm,h _ (by omega)];exact v,r⟩
  · rintro ⟨t,v,b⟩
    have l := late_start high b.1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show m≤t by omega)
    rw [Nat.add_comm,h _ (by omega)] at v
    exact ⟨i,v,(first_shift a).mp b⟩

theorem dates_constant (u : y%3≠0) (r : Regular (FirstOn y A)) :
    ∃ N, ∃ c : Prop, ∀ t, N≤t → (A t ↔ c) := by
  have p : 0<y := by omega
  obtain ⟨m,L,k⟩ := timed_step (dates_periodic p r) y
  obtain ⟨N,c,h⟩ := k.units r
  refine ⟨N,c,fun t v => (dyadic_answer p A t).symm.trans (h _ ?_ (.inl (Ternary.unit _ _ u)))⟩
  exact Nat.le_trans v (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_mul_of_pos_right _ p))

end Collatz.Basin
