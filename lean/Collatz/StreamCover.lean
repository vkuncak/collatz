import Collatz.StreamPostpone

/-!
# Reading the classes that remain

A **surviving word** is a string of $d$ low bits whose value $x$
has no contracting prefix through step $d$. By the previous section,
for these and only these words no fixed deadline works on all large
members of the class. These are just the prefixes from the
[record search](results.html#r-record-filter) satisfying
`BandRecord.Growing`. We include the empty word.

Could we recognize a slightly larger set of words with one fixed
finite automaton? We would like a small set of false positives,
as in [Chapter 69](Chapter69.html). Here is a family of words any
such machine must accept. After $d$ low ones we have had $d$
rises. If $2^{d+r}\le3^d$, even $r$ successive falls cannot force
a drop. **Every** continuation of length $r$ survives.
-/

namespace Collatz.Coverage

theorem growing {d x : Nat} : BandRecord.Growing d x ↔ ¬Contracts d x := by
  constructor
  · rintro g ⟨i,l,e⟩
    cases i with
    | zero => simp [oddCount] at e
    | succ i => exact Nat.not_lt_of_gt (g _ l (by omega)) e
  · intro n i l p
    have le : 2^i≤3^oddCount i x := Nat.le_of_not_lt (fun e => n ⟨i,l,e⟩)
    have o := WordGrowth.odd_three_pow (oddCount i x)
    have ev : 2^i%2=0 := by
      cases i with
      | zero => omega
      | succ i => rw [Nat.pow_succ]; omega
    omega

theorem extend {d x r : Nat} (live : ¬Contracts d x)
    (safe : 2^(d+r)≤3^oddCount d x) (u : Nat) :
    ¬Contracts (d+r) (x+2^d*u) := by
  rintro ⟨i,l,e⟩
  rcases Nat.le_total i d with before|after
  · exact live ((contract_lift (Nat.le_refl d) x u).mp ⟨i,before,e⟩)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le after
  rw [oddCount_add,(walk_lift d x u).2] at e
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) l)
    (Nat.le_trans safe (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))) e

def mask (d : Nat) := 2^d-1

theorem ones (d : Nat) : ¬Contracts d (mask d) := by
  rintro ⟨i,l,e⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  have yes : 2^i ∣ mask (i+r)+1 := by
    unfold mask
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _)]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [all_ones yes] at e
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_left (by decide) _) e

theorem accept_all {d r : Nat} (many : 2*r≤d) (u : Nat) :
    ¬Contracts (d+r) (mask d+2^d*u) := by
  apply extend (ones d)
  unfold mask
  rw [Pairs.ones]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le many
  rw [show 2*r+j+r=3*r+j by omega,Nat.pow_add,Nat.pow_add 3,
    Nat.pow_mul,Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
    (Nat.pow_le_pow_left (by decide) _)

end Collatz.Coverage
