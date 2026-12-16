import Collatz.StreamMistakes
import Collatz.ClockLimits

/-!
# Which infinite paths matter?

An infinite stream of ones survives. It represents $-1$ in the
two-adic integers. It does not represent a positive starting
integer. Positive integers have a 1 somewhere and end in zeros
forever in our reading direction.

An infinite surviving stream of this latter kind is an exact
witness of **escape**. Its positive starting integer has no
contracting prefix of any length. On a bounded orbit the
accumulated effect of the added ones eventually forces the
multiplier below one. Thus our witness has to escape.

Conversely an escaping orbit has a suffix whose every prefix
survives. Indeed the multiplier tends to infinity on that orbit
(`FallClock.escape_product`). If every suffix had a contracting
prefix, concatenating such prefixes would give multipliers below
one at arbitrarily late times. This direction uses a substantial
earlier result about the correction term on a nonrepeating path.
-/

namespace Collatz.Coverage

open FallClock

/-- Every finite truncation of the ordinary integer's digits survives. -/
def Forever (x : Nat) := ∀ d, ¬Contracts d (x%2^d)

theorem forever {x : Nat} : Forever x ↔ ∀ d, ¬Contracts d x := by
  have e (d : Nat) : Contracts d x ↔ Contracts d (x%2^d) := by
    have f := contract_lift (Nat.le_refl d) (x%2^d) (x/2^d)
    rwa [Nat.mod_add_div] at f
  simp only [Forever,← e]

theorem bounded_contracts {x B : Nat} (p : 0<x) (bound : ∀ t, walk t x≤B) :
    ∃ t, 3^oddCount t x<2^t := by
  let n := 3*B*B
  let t := 2*n+1
  let h := oddCount t x
  refine ⟨t,Nat.lt_of_not_le ?_⟩
  intro up
  have many : n<h := by
    apply Nat.lt_of_not_ge
    intro low
    have upper : 3^h≤2^(2*n) := by
      rw [Nat.pow_mul]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) low)
        (Nat.pow_le_pow_left (by decide) _)
    exact Nat.not_lt_of_ge (Nat.le_trans up upper)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have cost := height_cost (t:=t) (fun i _ => bound i)
  have bad : (3*B+h)*3^h ≤ n*3^h := by
    calc
      _ ≤ (3*B+h)*(3^h*x) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ p)
      _ ≤ 3*B*(2^t*walk t x) := cost
      _ ≤ 3*B*(3^h*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul up (bound _))
      _ = _ := by unfold n; ac_rfl
  have := Nat.le_of_mul_le_mul_right bad (Nat.pow_pos (by decide))
  omega

theorem escapes {x : Nat} (p : 0<x) (w : Forever x) : Escapes T x := by
  rw [escapes_iff_no_repeat]
  intro rep
  obtain ⟨B,h⟩ := repeat_bounded (x:=x) rep
  obtain ⟨t,e⟩ := bounded_contracts p h
  exact forever.mp w t ⟨t,Nat.le_refl _,e⟩

theorem escapes_suffix {x : Nat} (esc : Escapes T x) :
    ∃ i, Forever (walk i x) := by
  apply Classical.byContradiction
  intro neg
  have drop (i : Nat) : ∃ j, 3^oddCount j (walk i x)<2^j := by
    apply Classical.byContradiction
    intro no
    refine neg ⟨i,forever.mpr ?_⟩
    rintro d ⟨j,_,t⟩
    exact no ⟨j,t⟩
  have late (n : Nat) : ∃ t, n≤t ∧ 3^oddCount t x≤2^t := by
    induction n with
    | zero => exact ⟨0,Nat.le_refl _,by simp [oddCount]⟩
    | succ n ih =>
      obtain ⟨t,l,h⟩ := ih
      obtain ⟨j,s⟩ := drop t
      have pos : 0<j := by
        cases j with
        | zero => simp [oddCount] at s
        | succ j => omega
      exact ⟨t+j,by omega,by rw [oddCount_add,Nat.pow_add,Nat.pow_add]
                             exact Nat.mul_le_mul h (Nat.le_of_lt s)⟩
  obtain ⟨n,high⟩ := escape_product esc 1
  obtain ⟨t,le,u⟩ := late n
  exact Nat.not_lt_of_ge u (by simpa using high t le)

theorem witness : (∃ x, 0<x ∧ Escapes T x) ↔ ∃ y, 0<y ∧ Forever y := by
  constructor
  · rintro ⟨x,p,esc⟩
    obtain ⟨i,h⟩ := escapes_suffix esc
    exact ⟨_,walk_pos p i,h⟩
  · rintro ⟨y,p,h⟩
    exact ⟨y,p,escapes p h⟩

end Collatz.Coverage
