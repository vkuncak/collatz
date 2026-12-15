import Collatz.LocalVisitors

/-!
# A gap certificate with two pairs of powers

For the two gap tests of `Multiplier.tests_at` we
could check about a million pairs of exponents.
Two carefully chosen pairs suffice. They come from
the fractions $306/485$ and $359/569$, which bracket
$\log_3 2$. Look at the determinant
$$
                 359\cdot485-306\cdot569=1 .
$$
It means that any integer pair $(k,d)$ has a unique
integer expression
$$
  (k,d)=r(359,569)+s(306,485)
$$
with $r=485k-306d$, $s=359d-569k$. If $0<d<1054$
the two coefficients cannot both be positive. At
least one is positive because $d>0$.

Suppose $r>0$. The ratio $3^k/2^d$ is a product
of $r$ copies of $3^{359}/2^{569}$ and $-s$
copies of $2^{485}/3^{306}$. Each factor is at
least $1024/1023$. When $s>0$ use the reciprocal.
The proof `Multiplier.power_multiple` multiplies
out the denominators. Lean checks the four numerical
inequalities by kernel reduction.

## Exercise 33.1

**Statement.** Why does this particular argument
stop at 1,054? What happens at the sum of the
two pairs of exponents?

<details class="proof" markdown="1">
<summary>Solution</summary>

At $(665,1054)$ both coefficients are one.
The factors face in opposite directions. In fact
$2^{1054}<3^{665}$ yet $1023\cdot 3^{665}<1024\cdot 2^{1054}$.
The near equality is useful in the other direction
for the [growth argument](Chapter03.html).
This shows a limitation of this certificate. It gives
no disagreement of the visit tests.
</details>
-/

namespace Collatz.Multiplier

open LastSource

theorem power_multiple {p q a b c d k r i j M : Nat}
    (u : 0<q) (f : q^b≤p^a) (g : p^c≤q^d)
    (cost : M*q^b≤(M-1)*p^a)
    (left : k+c*j=a*(i+1)) (right : r+d*j=b*(i+1)) :
    M*q^r≤(M-1)*p^k := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos u (n:=d*j))
  calc
    _ = M*q^b*(q^b)^i := by
      rw [Nat.mul_assoc,← Nat.pow_add,right,Nat.pow_mul,Nat.pow_succ',Nat.mul_assoc]
    _ ≤ (M-1)*p^a*(p^a)^i := Nat.mul_le_mul cost (Nat.pow_le_pow_left f _)
    _ = (M-1)*p^k*(p^c)^j := by
      rw [Nat.mul_assoc,← Nat.pow_succ',← Nat.pow_mul,← left,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
    _ ≤ _ := by rw [Nat.pow_mul];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _)

theorem power_pair {k d : Nat} (pos : 0<d) (l : d<1054) :
    1024*2^d≤1023*3^k ∨ 1024*3^k≤1023*2^d := by
  have a : 2^569≤3^359 := by decide +kernel
  have b : 3^306≤2^485 := by decide +kernel
  by_cases t : 359*d≤569*k
  · left
    have u : 306*d<485*k := by omega
    exact power_multiple (i:=485*k-306*d-1) (j:=569*k-359*d)
      (M:=1024) (by decide) a b (by decide +kernel) (by omega) (by omega)
  right
  have r : 485*k≤306*d := by
    apply Nat.le_of_not_gt
    intro f
    omega
  exact power_multiple (i:=359*d-569*k-1) (j:=306*d-485*k)
    (M:=1024) (by decide) b a (by decide +kernel) (by omega) (by omega)

theorem gap_pair : CoversGaps 1024 1024 ∧ GapThrough 1024 1024 := by
  constructor
  · refine ⟨by decide,?_⟩
    intro d k p l _ _ b
    have t := power_pair (k:=k) p (by omega)
    omega
  intro d k p l _ b
  have t := power_pair (k:=k) p (by omega)
  omega

theorem gap_changes :
    2^1054<3^665 ∧ 1023*3^665<1024*2^1054 := by decide +kernel

end Collatz.Multiplier
