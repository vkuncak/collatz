import Collatz.StreamResizing

/-!
# Two ways to refine the table

Write $z=p/(1-p)$ for the odds of a rise. Give a start
in one period $0\le x<2^d3^r$ mass
$$
                \frac{z^{h_d(x)}}{(1+z)^d3^r}.
$$
Adding one ternary digit gives three children of equal
mass. Adding one binary digit gives **one rise and one
fall**, since the two possible heights differ by the odd
integer $3^{h+r}$. The two children again have total mass
equal to the old mass. Both refinements can only reduce
the mass of starts passing the test, since a rival can
always continue along a common tail.

Write $U(d,r)$ for the mass passing the test and
$W_d=U(d,0)$. We next compare $U$ and $W$ without
making any assumptions about random orbits.
-/

namespace Collatz.Credit

variable {x d r : Nat}

theorem two_parts (d r : Nat) : stride (d+1) r=stride d r+stride d r := by
  rw [stride,stride,Nat.pow_succ',Nat.mul_assoc,Nat.two_mul]

theorem three_parts (d r : Nat) : stride d (r+1)=stride d r+stride d r+stride d r := by
  rw [stride,stride,Nat.pow_succ,← Nat.mul_assoc];omega

theorem count_pair (x d r : Nat) :
    (oddCount (d+1) x=oddCount d x ∧
        oddCount (d+1) (x+stride d r)=oddCount d x+1) ∨
    (oddCount (d+1) x=oddCount d x+1 ∧
        oddCount (d+1) (x+stride d r)=oddCount d x) := by
  obtain ⟨a,b⟩ := move_target x d r
  rw [oddCount_add,oddCount_add d 1 (x+_),a,b]
  have := WordGrowth.odd_three_pow (oddCount d x+r)
  simp only [oddCount]
  omega

theorem earlier (a : ¬byRises (d+1) r (x+stride d r)) : ¬byRises d r x :=
  fun p => restrict a (Nat.le_succ _) (Nat.le_refl _) ((rise_period ..).mpr p)

theorem one_trit (a : ¬byRises d (r+1) (x+stride d r)) : ¬byRises d r x :=
  fun p => restrict a (Nat.le_refl _) (Nat.le_succ _) ((rise_period ..).mpr p)

end Collatz.Credit
