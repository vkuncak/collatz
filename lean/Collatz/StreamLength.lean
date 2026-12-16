import Collatz.StreamLanding

/-!
# A bit that finite memory cannot recover

Look at binary length modulo two. It is an extremely easy property
of the **output** string. A reader toggles one bit for each digit.
If a finite automaton on the **input** could do the same, then
repeating the same two input bits would eventually give periodic
answers. We prove this is impossible, using integer inequalities.

For any positive $x,y$, the change in the top bit position on
multiplying $x$ by $y$ is either $\lfloor\log_2 y\rfloor$ or
one more. Its parity therefore determines the exact change.
-/

namespace Collatz.ReturnBits

theorem band {x : Nat} (p : 0<x) :
    2^x.log2 ≤ x ∧ x < 2^(x.log2+1) :=
  ⟨Nat.log2_self_le (by omega),(Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)⟩

theorem product_band {x y : Nat} (p : 0<x) (q : 0<y) :
    x.log2+y.log2 ≤ (x*y).log2 ∧ (x*y).log2 ≤ x.log2+y.log2+1 := by
  have nz := Nat.ne_of_gt (Nat.mul_pos p q)
  constructor
  · apply Nat.le_of_not_lt
    rw [Nat.log2_lt nz,Nat.pow_add]
    exact Nat.not_lt.mpr (Nat.mul_le_mul (band p).1 (band q).1)
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt nz,show (x.log2+y.log2+1).succ=x.log2+1+(y.log2+1) by omega,Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (band p).2 (band q).2

/-- After at most a steps, the larger base b wins by a factor of two. -/
theorem pull_away {a b : Nat} (p : 0<a) (e : a<b) : 2*a^a ≤ b^a := by
  have aux (n : Nat) : (a+n)*a^n ≤ a*b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc a,← Nat.add_assoc]
      calc
        _ = (a+n)*a^n*a+a*a^n := by grind
        _ ≤ (a*b^n)*a+a*b^n := Nat.add_le_add
          (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        _ = a*b^n*(a+1) := by rw [Nat.mul_succ]
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have := aux a
  rw [show a+a=a*2 by omega,Nat.mul_assoc] at this
  exact Nat.le_of_mul_le_mul_left this p

/-- At a fixed starting scale two different integer bases eventually
give different top bit positions. -/
theorem rigid {a b x : Nat} (p : 0<x) (u : 0<a) (v : 0<b)
    (same : ∀ n : Nat, (x*a^n).log2=(x*b^n).log2) : a=b := by
  have imp {a b : Nat} (l : 0<a) (gt : a<b) (eq : (x*a^a).log2=(x*b^a).log2) : False := by
    have lo := (band (Nat.mul_pos p (Nat.pow_pos (n:=a) l))).1
    have hi := (band (Nat.mul_pos p (Nat.pow_pos (n:=a) (Nat.lt_trans l gt)))).2
    rw [← eq,Nat.pow_succ] at hi
    have := Nat.mul_le_mul_left x (pull_away l gt)
    rw [Nat.mul_left_comm x 2] at this
    omega
  rcases Nat.lt_trichotomy a b with gt|e|lt
  · exact False.elim (imp u gt (same a))
  · exact e
  · exact False.elim (imp v lt (same b).symm)

/-!
## No periodic length parity for powers

Here is a reusable test for a geometric sequence $x a^n$ with
$x>0$ and odd $a>1$. If the length parities agreed at distance
$p>0$ from some date onwards, the multiplier $a^p$ would always
increase the top bit position by the same even amount $j$.
At every multiple of $p$ the sequence would have the same
length as one multiplying by $2^j$. Different integer bases
eventually differ by a factor of two (`ReturnBits.rigid`).
-/

theorem parity_shift {x y : Nat} (p : 0<x) (q : 0<y)
    (e : x.log2%2=(x*y).log2%2) :
    (x*y).log2 = x.log2 + (y.log2 + y.log2%2) := by
  have := product_band p q
  omega

theorem odd_powers {a x : Nat} (big : 1<a) (odd : a%2=1) (pos : 0<x)
    (N p : Nat) (pp : 0<p) :
    ¬ ∀ n, N≤n → (x*a^n).log2%2=(x*a^(n+p)).log2%2 := by
  intro loop
  have pa : 0<a := by omega
  let j := (a^p).log2+(a^p).log2%2
  have jump (n : Nat) (l : N≤n) : (x*a^(n+p)).log2=(x*a^n).log2+j := by
    have h := loop n l
    rw [Nat.pow_add,← Nat.mul_assoc] at h ⊢
    exact parity_shift (Nat.mul_pos pos (Nat.pow_pos pa)) (Nat.pow_pos pa) h
  have series (m : Nat) : (x*a^(N+p*m)).log2=(x*a^N).log2+j*m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ p,← Nat.add_assoc,jump _ (by omega),ih,Nat.mul_succ j,Nat.add_assoc]
  have eq : a^p = 2^j := by
    apply rigid (Nat.mul_pos pos (Nat.pow_pos (n:=N) pa)) (Nat.pow_pos pa) (Nat.two_pow_pos j)
    intro m
    rw [Nat.mul_assoc,← Nat.pow_mul,← Nat.pow_add,series,← Nat.pow_mul]
    have u : 0<x*a^N := Nat.mul_pos pos (Nat.pow_pos pa)
    let z := x*a^N
    have bytwo (t : Nat) : (z*2^t).log2=z.log2+t := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.pow_succ',Nat.mul_left_comm,Nat.log2_two_mul
          (Nat.ne_of_gt (Nat.mul_pos u (Nat.two_pow_pos t))),ih,Nat.add_assoc]
    exact (bytwo _).symm
  have oddp : a^p%2=1 := by rw [Nat.pow_mod,odd,Nat.one_pow]
  have more : 1 < a^p := Nat.pow_lt_pow_right big pp
  cases hj : j with
  | zero => rw [hj,Nat.pow_zero] at eq; omega
  | succ i => rw [eq,hj,Nat.pow_succ] at oddp; omega

end Collatz.ReturnBits
