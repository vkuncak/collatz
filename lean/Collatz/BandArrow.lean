import Collatz.BandLocal

/-!
# One ternary digit tells us the previous odd value

Forget the even states for a moment. Call two
successive odd values $x,y$. While the trajectory
stays high there are three possibilities
(`Band.Arrow`).

| Steps from $x$ | Equation | $y\bmod3$ |
| --- | --- | --- |
| One step without overflow | $2y=3x+1$ | 2 |
| That step and an extra halving | $4y=3x+1$ | 1 |
| One step with overflow | $2y+2^{64}=3x+1$ | 0 |

Why no fourth line? An overflow from $x<L$ gives
at most $L/2-1$. One more halving would leave the
interval. Likewise two even inputs in succession
force a departure.

Since $2^{64}\equiv1\pmod3$, the last column
distinguishes all three cases (`Band.trit`).
Read the right equation from $y$, then solve for $x$.
There is **at most one** preceding odd value
(`Band.unique_previous`). A solution below $H$ or
at least $L$ is discarded. The proof of `Band.next_odd`
asks for one spare step to ensure the last even
value also has to lead to an odd one.
-/

namespace Collatz.Band

open Wrap

inductive Arrow (x y : Nat) : Prop
  | rise (eq : 2*y=3*x+1)
  | pair (eq : 4*y=3*x+1) (small : y<L/2)
  | wrap (eq : 2*y+2*L=3*x+1) (small : y<L/2)

variable {x y z v h i j t : Nat}

theorem next_odd (pos : 1≤t) (a : Tall (t+2) x) (o : x%2=1) :
    ∃ y, Arrow x y ∧ y%2=1 ∧ Tall t y := by
  have p := a.start.2
  have b := a.next (i:=t+1) (Nat.le_refl _)
  have l := b.start.2
  have r : 2*step 64 x=3*x+1 ∨ 2*step 64 x+2*L=3*x+1 := by
    rw [← advance_eq p]
    unfold advance L
    simp only [o,show ¬(1:Nat)=0 by decide,ite_false]
    split <;> omega
  by_cases e : step 64 x%2=0
  · have k := halve l e
    have u := (b.next (i:=t) (by omega)).start.1
    have odd : step 64 (step 64 x) % 2 = 1 := by
      -- The spare step rules out two consecutive even inputs.
      exact odd_after_even b (by omega) e
    refine ⟨step 64 (step 64 x),?_,odd,b.next (by omega)⟩
    unfold L at r p l
    unfold H at u
    apply Arrow.pair
    · omega
    unfold L
    omega
  refine ⟨step 64 x,?_,by omega,b.take (by omega)⟩
  rcases r with r|r
  · exact Arrow.rise r
  apply Arrow.wrap r
  unfold L at p r ⊢
  omega

theorem trit (a : Arrow x y) :
    (y%3=2 ∧ x=2*(y/3)+1) ∨
    (y%3=1 ∧ y<L/2 ∧ x=4*(y/3)+1) ∨
    (y%3=0 ∧ y<L/2 ∧ x=6148914691236517205+2*(y/3)) := by
  cases a with
  | rise eq => left;omega
  | pair eq small => exact .inr (.inl ⟨by omega,small,by omega⟩)
  | wrap eq small =>
    unfold L at eq
    exact .inr (.inr ⟨by omega,small,by omega⟩)

theorem unique_previous (a : Arrow x y) (b : Arrow z y) : x=z := by
  have ra := trit a
  have rb := trit b
  omega

theorem back_next (a : Arrow x y) (g : High x) (e : back i x=false) :
    back (i+1) y=false := by
  rcases trit a with ⟨r,d⟩|⟨r,h,d⟩|⟨r,h,d⟩
  · simp [back,r,← d,e,Nat.not_lt_of_ge g.1,Nat.not_le_of_lt g.2]
  · simp [back,r,← d,e,Nat.not_lt_of_ge g.1,Nat.not_le_of_lt g.2,Nat.not_le_of_lt h]
  · simp [back,r,← d,e,Nat.not_lt_of_ge g.1,Nat.not_le_of_lt g.2,Nat.not_le_of_lt h]

end Collatz.Band
