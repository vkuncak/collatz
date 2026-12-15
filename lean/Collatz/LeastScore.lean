import Collatz.StoppedScore

/-!
# If it fails, follow the least bad input

Suppose a word never reaches 0 or 1. The least
such word $x$ (`Digit.FirstBad`) never drops below
its start. Otherwise it would enter the path of
a smaller bad word. Even starts drop and the
small odd inputs 3 and 5 are harmless. Therefore
every input on this path is at least seven.

An even input halves. At an odd input $u\ge7$,
even before reduction, twice the next value
is at most $(22/7)u$. Thus, writing $y$ for the
machine value at time $t$,
$$
             2^t y\le (22/7)^h x .
$$

Here is why the constants in the Lean proof are
useful. The elementary check
$(22/7)^{96}\le 2^{159}$ (`Digit.unit_seven`)
together with $y\ge x$ implies $96t\le159h$.
In particular at **every** positive time
$$
                 53h\ge32t .
$$

Consequently $5h-3t\ge t/53$. The excess grows
at least linearly along this one path
(`Digit.FirstBad.excess`). We never needed to
locate its cycle.
-/

namespace Collatz.Digit

open Wrap

def FirstBad (b x : Nat) :=
  ¬ Stops (b+1) x ∧ ∀ v < x, Stops (b+1) v

variable {b x r t : Nat}

theorem least (h : ¬Stops (b+1) r) : ∃ x, FirstBad b x := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    apply Classical.byContradiction
    intro no
    apply no
    refine ⟨r,h,fun x l => ?_⟩
    exact Classical.byContradiction (fun a => no (ih x l a))

theorem least_exists (a : ¬Ends b) : ∃ x, FirstBad b x := by
  apply Classical.byContradiction
  intro none
  exact a (fun x _ => Classical.byContradiction (fun h => none (least (r:=x) h)))

theorem FirstBad.low (a : FirstBad b x) (t : Nat) : x ≤ orbit (step (b+1)) t x := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨u,h⟩ := a.2 _ small
  exact a.1 ⟨t+u,by rwa [orbit_add]⟩

theorem FirstBad.word (a : FirstBad b x) : x<2^b := Nat.lt_of_le_of_lt (a.low 1) lower

theorem FirstBad.seven (a : FirstBad b x) : 7≤x := by
  have l := a.word
  have e : 1 < x := Nat.lt_of_not_ge (fun g => a.1 ⟨0,g⟩)
  have f : x≤step (b+1) x := a.low 1
  have q : x%2=1 := by
    have h : x≤T x := Nat.le_trans f (Nat.mod_le _ _)
    unfold T at h
    split at h <;> omega
  apply Nat.le_of_not_gt
  intro s
  by_cases d : b<4
  · rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl|rfl <;>
      rcases (show x=3 ∨ x=5 by omega) with rfl|rfl <;> exact Nat.not_le_of_lt (by decide) (a.low 4)
  have at_most (y : Nat) (c : T y<16) : step (b+1) y=T y := by
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le c
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt d)))
  rcases (show x=3 ∨ x=5 by omega) with rfl|rfl
  · have w := a.low 4
    rw [orbit,at_most 3 (by decide),show T 3=5 by decide,orbit,at_most 5 (by decide),
        show T 5=8 by decide,orbit,at_most 8 (by decide),show T 8=4 by decide,orbit,
        at_most 4 (by decide),orbit] at w
    exact Nat.not_le_of_lt (by decide) w
  have w := a.low 3
  rw [orbit,at_most 5 (by decide),show T 5=8 by decide,orbit,at_most 8 (by decide),
      show T 8=4 by decide,orbit,at_most 4 (by decide),orbit] at w
  exact Nat.not_le_of_lt (by decide) w

theorem unit_seven {y : Nat} (lo : 7≤x) (lim : y≤T x) :
    2^96*y^96 ≤ 2^(159*(x%2))*x^96 := by
  rw [← Nat.mul_pow]
  unfold T at lim
  split at lim
  · rename_i even
    rw [even,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.pow_le_pow_left (by omega) _
  rw [show x%2=1 by omega,Nat.mul_one]
  have a : 7*(2*y) ≤ 22*x := by omega
  have q : (22:Nat)^96≤7^96*2^159 := by decide +kernel
  have u := Nat.pow_le_pow_left a 96
  rw [Nat.mul_pow,Nat.mul_pow 22 x] at u
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=96) (a:=7) (by decide))
  rw [← Nat.mul_assoc (7^96) (2^159)]
  exact Nat.le_trans u (Nat.mul_le_mul_right _ q)

theorem FirstBad.excess (a : FirstBad b x) (t : Nat) : 32*t≤53*odds (b+1) t x := by
  have drop (n : Nat) :
      2^(96*n)*(orbit (step (b+1)) n x)^96 ≤ 2^(159*odds (b+1) n x)*x^96 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      let y := orbit (step (b+1)) n x
      have g := unit_seven (Nat.le_trans a.seven (a.low n)) (Nat.mod_le _ (2^b))
      have o : odds (b+1) 1 y=y%2 := by rw [odds_succ];rfl
      rw [orbit_succ,odds_add,o,Nat.mul_succ,Nat.pow_add,Nat.mul_assoc,Nat.mul_add,Nat.pow_add]
      apply Nat.le_trans (Nat.mul_le_mul_left _ g)
      rw [Nat.mul_left_comm,Nat.mul_comm (2^_) (2^(159*(y%2))),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ih
  have q := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.low t) _)) (drop t)
  have u := Nat.le_of_mul_le_mul_right q
    (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0<7) a.seven))
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp u
  omega

end Collatz.Digit
