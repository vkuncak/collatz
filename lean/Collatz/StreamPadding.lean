import Collatz.StreamEscape

/-!
# A family with just one free exponent

Fix $x>0$. Can we find a single $n$ with $x<2^n$ such that
$2^n+x$ drops below its own start by time $n$? The high 1 is
separated from the fixed low digits by a variable number of zeros.
This family of starts is a regular language.

One successful choice excludes $x$ as an infinite surviving path.
Conversely, a contraction at $x$ produces a fixed time at which
**all sufficiently high** copies have dropped. We do not need the
power gap for this equivalence. Omitting the bound $n$ on the
time of the test would invalidate this argument.

Thus the Collatz conjecture splits into a cycle problem and the
existence of such a test for every $x$. Neither part is resolved.
-/

namespace Collatz.Coverage

def Padded (x : Nat) := ∃ n, x<2^n ∧ Drops n (x+2^n)

def TailTest (x : Nat) := ∃ k a, ∀ n, a≤n → Drops k (x+2^n)

variable {x : Nat}

theorem padded_contracts (hit : Padded x) : ¬Forever x := by
  obtain ⟨n,_,e⟩ := hit
  intro no
  apply forever.mp no n
  apply (contract_lift (Nat.le_refl n) x 1).mp
  simpa using necessary e

theorem tail_test (no : ¬Forever x) : TailTest x := by
  have some : ∃ t, 3^oddCount t x<2^t := by
    apply Classical.byContradiction
    intro neg
    apply no
    apply forever.mpr
    rintro d ⟨i,_,p⟩
    exact neg ⟨i,p⟩
  obtain ⟨t,p⟩ := some
  refine ⟨t,t+walk t x,?_⟩
  intro n l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show t≤n by omega)
  have high : walk t x<2^r := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have q := lift_drop (Nat.le_refl t) (by decide : 0<1) p high
  refine ⟨t,Nat.le_refl _,?_⟩
  simpa [member,Nat.pow_add] using q

theorem padded (h : TailTest x) : Padded x := by
  obtain ⟨k,a,h⟩ := h
  let n := x+a+k
  obtain ⟨i,l,p⟩ := h n (by unfold n; omega)
  exact ⟨n,Nat.lt_of_le_of_lt (by unfold n; omega) Nat.lt_two_pow_self,
    i,by unfold n; omega,p⟩

theorem padding : Padded x ↔ ¬Forever x :=
  ⟨padded_contracts,fun h => padded (tail_test h)⟩

theorem regular_family : Padded x ↔ TailTest x :=
  ⟨fun h => tail_test (padded_contracts h),padded⟩

theorem no_escape :
    (∀ x, 0<x → Padded x) ↔ ¬∃ x, 0<x ∧ Escapes T x := by
  rw [witness]
  exact ⟨fun all ⟨x,p,h⟩ => padded_contracts (all x p) h,
    fun xno x p => padding.mpr (fun h => xno ⟨x,p,h⟩)⟩

theorem conjecture :
    CollatzConjecture ↔ (∀ x, 0<x → Padded x) ∧ ¬∃ x, NontrivialCycle x := by
  rw [conjecture_iff,no_escape]
  constructor
  · intro conv
    constructor
    · rintro ⟨x,p,e⟩
      obtain ⟨t,h⟩ := conv x p
      apply (escapes_iff_no_repeat T x).mp e
      exact ⟨t,t+2,by omega,by rw [orbit_add,h]; rfl⟩
    · exact fun ⟨x,c⟩ => c.avoids_one (conv x c.1)
  · rintro ⟨no,clean⟩ x p
    have r : FallClock.Repeats x := by
      apply Classical.byContradiction
      exact fun neg => no ⟨x,p,(escapes_iff_no_repeat T x).mpr neg⟩
    obtain ⟨i,j,l,e⟩ := r
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
    have cyc : Periodic T (walk i x) := ⟨d,by omega,by rw [walk,← orbit_add]; exact e.symm⟩
    by_cases a : walk i x=1
    · exact ⟨i,a⟩
    by_cases b : walk i x=2
    · exact ⟨i+1,by rw [orbit_succ,show orbit T i x=2 from b];rfl⟩
    exact False.elim (clean ⟨_,walk_pos p _,cyc,a,b⟩)

end Collatz.Coverage
