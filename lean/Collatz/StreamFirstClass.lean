import Collatz.StreamFirstSchedule

/-!
# Exactly which first visits are regular?

If $A$ is finite only finitely many integers can succeed.
If $A$ is cofinite we have changed the unrestricted basin
at only finitely many integers. In the latter case the
answer for target 1 is precisely [regularity of the
union](Chapter80.html), equivalent to Collatz.

The theorem (`Basin.first_dates`) puts no restriction on
how the set of dates was specified. Even just one congruence
class modulo an integer greater than one always gives a
nonregular first-visit language. Contrast ordinary sampling
of every third step, which detects the whole basin.
-/

namespace Collatz.Basin

def FiniteDates (A : Question) := ∃ L, ∀ t, L≤t → ¬A t

def CofiniteDates (A : Question) := ∃ L, ∀ t, L≤t → A t

variable {A : Question} {y : Nat}

theorem FiniteDates.small (a : FiniteDates A) (y : Nat) : Regular (FirstOn y A) := by
  obtain ⟨L,e⟩ := a
  refine ⟨_,basic_bound (n:=L+y) ?_⟩
  rintro x ⟨t,p,h⟩
  have v := Nat.lt_of_not_ge (fun l => e t l p)
  rw [Nat.pow_add]
  exact Nat.le_trans (start_bound h.1) (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt v)) (Nat.le_of_lt Nat.lt_two_pow_self))

theorem CofiniteDates.same (a : CofiniteDates A) (y : Nat) :
    ∃ L, AgreeFrom (FirstOn y A) (visitsTarget y) L := by
  obtain ⟨L,h⟩ := a
  refine ⟨2^L*y+1,fun x high => ?_⟩
  rw [firstVisit_iff]
  exact ⟨fun ⟨t,_,p⟩ => ⟨t,p⟩,fun ⟨t,p⟩ => ⟨t,h t (Nat.le_of_lt (late_start high p.1)),p⟩⟩

theorem CofiniteDates.iff (a : CofiniteDates A) (y : Nat) :
    Regular (FirstOn y A) ↔ Regular (visitsTarget y) := by
  obtain ⟨L,k⟩ := a.same y
  have b : AgreeFrom (visitsTarget y) (FirstOn y A) L := fun x i => (k x i).symm
  exact ⟨b.regular,k.regular⟩

theorem unit_dates (u : y%3≠0) (A : Question) :
    Regular (FirstOn y A) ↔ FiniteDates A ∨ (CofiniteDates A ∧ Regular (visitsTarget y)) := by
  constructor
  · intro r
    obtain ⟨N,c,h⟩ := dates_constant u r
    by_cases b : c
    · have a : CofiniteDates A := ⟨N,fun t l => (h t l).mpr b⟩
      exact .inr ⟨a,(a.iff y).mp r⟩
    exact .inl ⟨N,fun t l p => b ((h t l).mp p)⟩
  rintro (a|⟨b,r⟩)
  · exact a.small y
  exact (b.iff y).mpr r

theorem first_dates (A : Question) :
    Regular (FirstOn 1 A) ↔ FiniteDates A ∨ (CofiniteDates A ∧ CollatzConjecture) := by
  rw [unit_dates (y:=1) (by decide),show visitsTarget 1=reaches from rfl,union_regular]

theorem one_residue {m i : Nat} (p : 1<m) (l : i<m) (u : y%3≠0) :
    ¬Regular (FirstOn y (fun t => t%m=i)) := by
  rw [unit_dates u]
  rintro (⟨L,h⟩|⟨⟨L,h⟩,_⟩)
  · have b := Nat.le_mul_of_pos_right L (show 0<m by omega)
    exact h (i+L*m) (by omega) (by dsimp only;rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt l])
  · have b := Nat.le_mul_of_pos_right L (show 0<m by omega)
    have c := h (L*m) b
    have d := h (1+L*m) (by omega)
    dsimp only at c d
    rw [Nat.mul_mod_left] at c
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt p] at d
    omega

end Collatz.Basin
