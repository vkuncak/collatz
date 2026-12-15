import Collatz.DigitShadow
import Collatz.SameSource

/-!
# Can a large exact cycle miss a bit?

Suppose an exact orbit starts at or above $2^b$ with
bit $b$ clear. It must be at least $2^{b+1}$. Even a
halving leaves it at or above $2^b$. Repeating the
argument keeps the orbit high as long as the bit stays
clear (`Digit.ZeroRun.high`).

Assume now that we are on an exact cycle missing this
bit. The low $b+1$ bits follow a closed machine path
(`Digit.ZeroRun.trace`). Both paths use the same parity
word. Its slope $3^h/2^t$ is strictly below one, a
necessary condition for an exact positive cycle with
$h$ odd inputs in $t$ steps (`Multiplier.cycle_multiplier`).

Here is the only machine hypothesis we need
(`Digit.Faithful`). Whenever a closed machine path has
slope below one, running exact $T$ on its starting word
gives that very path. The [sign theorem](Chapter01A.html)
implies it for $b=63$ (`Digit.faithful63`).

The original exact orbit and this second exact orbit now
have identical parities forever. They must start at the
same number, by `Digit.equal_future` for $b=0$.
So the original cycle is small (`Digit.small_copy`).
-/

namespace Collatz.Digit

def ZeroRun (b n x : Nat) := ∀ i ≤ n, bit b (walk i x) = 0

theorem ZeroRun.trace {b n x : Nat} (z : ZeroRun b n x) :
    shadow (b+1) n (x%2^(b+1)) x :=
  (shadow_iff _ _).mpr ⟨rfl,fun _ _ a => z _ a⟩

theorem ZeroRun.high {b n x : Nat} (z : ZeroRun b n x) (p : 2^b ≤ x)
    (i : Nat) (u : i ≤ n) : 2^b ≤ walk i x := by
  induction i with
  | zero => exact p
  | succ i ih =>
    have l := ih (by omega)
    have e := erase (z i (by omega))
    have bnd : 2^(b+1) ≤ walk i x := by
      apply Nat.le_of_not_lt
      intro h
      rw [Nat.mod_eq_of_lt h] at e
      exact Nat.not_lt_of_ge l (e ▸ Nat.mod_lt (walk i x) (Nat.two_pow_pos b))
    rw [Nat.pow_succ] at bnd
    rw [walk,orbit_succ,T]
    change 2^b ≤ if walk i x%2=0 then walk i x/2 else (3*walk i x+1)/2
    split <;> omega

theorem zeros_extend {x t b : Nat} (pos : 0 < t) (closed : walk t x=x)
    (z : ZeroRun b t x) (j : Nat) : ZeroRun b j x := by
  intro i _
  suffices ∀ i, bit b (walk i x) = 0 from this i
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k ≤ t
    · exact z k h
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ k by omega)
    change orbit T t x=x at closed
    rw [walk,orbit_add,closed]
    exact ih l (by omega)

def Faithful (b : Nat) : Prop :=
  ∀ r t, 0 < t → orbit (Wrap.step (b+1)) t r = r →
    3^Wrap.odds (b+1) t r < 2^t → ∀ i, orbit (Wrap.step (b+1)) i r = walk i r

theorem faithful63 (sep : Wrap.Separated) : Faithful 63 := by
  intro r t p lap l i
  rcases sep r t p lap with a|a
  · exact (Wrap.true_path (Wrap.repeats_clear p lap a i)).1
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt l) a)

theorem small_copy {b : Nat} (sep : Faithful b) {x t : Nat} (pos : 0 < t)
    (closed : walk t x = x) (z : ZeroRun b t x) :
    x < 2^b := by
  let r := x%2^(b+1)
  have size : r < 2^b := by
    have a : bit b x = 0 := z 0 (by omega)
    unfold r
    rw [erase a]
    exact Nat.mod_lt _ (Nat.two_pow_pos b)
  have lap : orbit (Wrap.step (b+1)) t r = r :=
    (z.trace t (Nat.le_refl _)).symm.trans (congrArg (·%2^(b+1)) closed)
  have ct : oddCount t x = Wrap.odds (b+1) t r := shadow_count z.trace
  have profit := Multiplier.cycle_multiplier pos closed
  rw [ct] at profit
  have eq (i : Nat) : walk i x%2^(b+1) = walk i r := by
    have a : walk i x%2^(b+1)=orbit (Wrap.step (b+1)) i r :=
      (zeros_extend pos closed z i).trace i (Nat.le_refl _)
    exact a.trans (sep r t pos lap profit i)
  have one (i : Nat) : bit 0 (walk i x) = bit 0 (walk i r) := by
    rw [← eq i]
    simp only [bit,Nat.pow_zero,Nat.div_one,parity (Nat.succ_pos b)]
  have a : x=r := equal_future (b:=0) (by simp only [Nat.pow_zero];omega) one
  exact a.symm ▸ size

end Collatz.Digit
