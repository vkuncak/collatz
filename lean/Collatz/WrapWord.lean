import Collatz.Wrapped
import Collatz.BinaryRoot
import Collatz.ResidueProduct

/-!
# Searching for a cycle by its parity sequence

Here is an optional way to look for a loop at a wide word
size without trying every input. Write down the parity of
each input (`Wrap.parities`). For a proposed list $u$ of
length $n$, let $h$ count odd inputs. Compute a constant
$C$ by beginning at zero. At step $i$, counting from zero,
leave $C$ alone for an even input and replace it by
$3C+2^i$ for an odd one. This is the same constant
(`ResidueProduct.C`) used later for ordinary parity words.

For example, for odd, odd, even the constant is 5. Without
overflow we would have $8y=9x+5$. Every wrap in a $w$-bit
numerator removes a multiple of $2^w$ from the corresponding
equation. In general (`Wrap.affine`) gives
$$
       2^n y+2^w z=3^h x+C
$$
for some integer $z\ge0$. To return to $x$ we therefore need
$$
      (3^h-2^n)x+C\equiv0\pmod {2^w}.
$$
-/

namespace Collatz.Wrap

open ResidueProduct WordGrowth

def parities (w : Nat) : Nat → Nat → Word
  | 0, _ => []
  | n+1, x => (x%2 == 1) :: parities w n (step w x)

theorem letters (w n x : Nat) : (parities w n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [parities,ih]

theorem one_step {w : Nat} (pos : 0<w) (x : Nat) :
    2 * step w x + 2^w * (T x / 2^(w-1)) =
    (if x % 2 = 1 then 3*x+1 else x) := by
  have eq : 2^w = 2 * 2^(w-1) := by
    cases w with
    | zero => omega
    | succ n => exact Nat.pow_succ'
  rw [step, eq, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
  unfold T
  split <;> split <;> omega

theorem affine {w : Nat} (pos : 0<w) (n x : Nat) :
    ∃ z, 2^n*orbit (step w) n x + 2^w*z =
      3^ones (parities w n x)*x + C (parities w n x) := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp [parities,orbit,C,ones]⟩
  | succ n ih =>
    let v := parities w n (step w x)
    obtain ⟨z,a⟩ := ih (step w x)
    change _ + _ = 3^ones v*_+C v at a
    refine ⟨2*z+3^ones v*(T x/2^(w-1)),?_⟩
    rw [orbit,Nat.pow_succ',Nat.mul_assoc,Nat.mul_add (2^w),Nat.mul_left_comm (2^w) 2,
        ← Nat.add_assoc,← Nat.mul_add, a, Nat.mul_add,Nat.add_right_comm,
        Nat.mul_left_comm 2 (3^ones v), Nat.mul_left_comm (2^w) (3^ones v), ← Nat.mul_add,
        one_step pos]
    change _ = 3^ones ((x%2 == 1)::v)*x + C ((x%2 == 1)::v)
    by_cases p : x%2=1
    · have eq : ones (true::v) = ones v+1 := by simp [ones]
      simp only [p,beq_self_eq_true,ite_true,C,eq,Nat.pow_succ,Nat.mul_add,Nat.mul_one,
        Nat.mul_assoc,Nat.add_assoc]
    · have eq : ones (false::v) = ones v := by simp [ones]
      rw [show (x%2 == 1) = false by simp [p]]
      simp [p,C,eq]

/-!
## One possible start

For $n>0$ the multiplier in the congruence is odd. Determine
the digits of $x$ from the low end up. Each new bit has two
choices. Exactly one satisfies the congruence at the next
precision. The program (`WordGrowth.binaryRoot`) implements
this rule. To avoid negative numbers, Lean adds the multiple
$2^n2^w$ to the multiplier.

Thus for each proposed word there is just **one candidate**
in $[0,2^w)$ (`Wrap.reconstruct`). Replay it. The congruence
alone does not guarantee that a trace closes, has the proposed
parities, or avoids both exits.
-/

def source (w : Nat) (u : Word) :=
  binaryRoot (3^ones u + 2^u.length*(2^w-1)) (C u) w

theorem reconstruct {w n x : Nat} (pos : 0<w) (len : 0<n) (size : x < 2^w)
    (loop : orbit (step w) n x = x) :
    source w (parities w n x) = x := by
  obtain ⟨z,e⟩ := affine pos n x
  rw [loop] at e
  let u := parities w n x
  change 2^n*x+2^w*z=3^ones u*x+C u at e
  rw [source,letters]
  have odd : (3^ones u + 2^n*(2^w-1))%2=1 := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt len)
    rw [Nat.add_mod,odd_three_pow,Nat.pow_succ',Nat.mul_assoc,Nat.mul_mod_right]
  apply (binaryRoot_eq odd size).mpr
  refine ⟨z+2^n*x,?_⟩
  rw [Nat.add_mul,Nat.add_right_comm, ← e,Nat.mul_add (2^w),Nat.add_comm (2^n*x), Nat.add_assoc]
  congr 1
  rw [Nat.mul_right_comm (2^n), Nat.mul_comm (2^n*x), Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.two_pow_pos w)]

end Collatz.Wrap
