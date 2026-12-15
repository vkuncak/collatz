import Collatz.WidthDigits

/-!
# Why these digits repeat

For example, the successive quotients for $-1/3$
are $1,2,1,2,\ldots$ and the bits from the low end
are $1,0,1,0,\ldots$.

In general, $2^bR_d^b(c)$ is congruent to $c$
modulo $d$. Once $0<c\le2^b$, the quotient lies
between 1 and $d$ (`Width.small`). These $d$
possibilities have distinct residues. If $2^n$
is congruent to 1 modulo $d$, then the quotient
at $b+n$ is the same (`Width.carry_repeat`).
For $c=0$ every quotient is zero.

There is such an $n$ with $1\le n\le d$
(`Width.period`). Two powers in $2^0,2^1,\ldots,2^d$ have
the same residue. Cancel the smaller power.
-/

namespace Collatz.Width

open Digit WordGrowth

variable {b c d n : Nat}

theorem cancel_two (odd : d%2=1) {x y : Nat}
    (e : (2*x)%d=(2*y)%d) : x%d=y%d := by
  let u := d/2+1
  have inv : u*2=d+1 := by unfold u; omega
  have lift (x : Nat) : u*((2*x)%d)%d=x%d := by
    rw [Nat.mul_mod_mod,← Nat.mul_assoc,inv,Nat.succ_mul,Nat.mul_add_mod]
  rw [← lift x,e,lift]

theorem cancel_pow (odd : d%2=1) {x y : Nat}
    (e : (2^b*x)%d=(2^b*y)%d) : x%d=y%d := by
  induction b with
  | zero => simpa using e
  | succ b ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at e
    exact ih (cancel_two odd e)

theorem period (odd : d%2=1) : ∃ n>0, n≤d ∧ 2^n%d=1%d := by
  obtain ⟨i,j,h,l,e⟩ := pair (L:=d) (fun t => 2^t%d) (fun _ _ => Nat.mod_lt _ (by omega))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  rw [Nat.pow_add] at e
  exact ⟨n,by omega,by omega,cancel_pow (b:=i) odd (by rw [Nat.mul_one,e])⟩

theorem carry_mod (odd : d%2=1) (c b : Nat) : (2^b*carry d c b)%d=c%d := by
  rw [← residual odd,Nat.mul_add_mod]

theorem small (odd : d%2=1) (l : c≤2^b) : carry d c b≤d := by
  have h : d*(binaryRoot d c b+1) ≤ d*2^b :=
    Nat.mul_le_mul_left d (binaryRoot_lt d c b)
  rw [Nat.mul_succ,Nat.mul_comm d (2^b)] at h
  have e := residual odd c b
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a:=2^b)
  rw [Nat.mul_succ]
  omega

theorem carry_zero (odd : d%2=1) (b : Nat) : carry d 0 b=0 := by
  have h := residual odd 0 b
  have e : binaryRoot d 0 b=0 :=
    (binaryRoot_eq odd (Nat.two_pow_pos b)).mpr (by simp)
  rw [e,Nat.mul_zero,Nat.zero_add] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) (by rw [Nat.mul_zero];exact h.symm)

theorem carry_positive (odd : d%2=1) (p : 0<c) (b : Nat) : 0<carry d c b := by
  have h := residual odd c b
  by_cases e : carry d c b=0
  · rw [e,Nat.mul_zero] at h
    omega
  omega

theorem carry_repeat (odd : d%2=1) (r : 2^n%d=1%d) (l : c≤2^b) :
    carry d c (b+n)=carry d c b := by
  have m : carry d c (b+n)%d = carry d c b%d := by
    have e := carry_mod odd c (b+n)
    rw [Nat.pow_add,Nat.mul_assoc,← Nat.mul_mod_mod,← Nat.mod_mul_mod (2^n),
        r,Nat.mod_mul_mod,Nat.one_mul,Nat.mul_mod_mod] at e
    exact cancel_pow (b:=b) odd (e.trans (carry_mod odd c b).symm)
  by_cases h : c=0
  · subst c
    rw [carry_zero odd,carry_zero odd]
  have pos := carry_positive odd (by omega : 0<c)
  have p := pos b
  have q := pos (b+n)
  have u := small odd l
  have v := small odd (Nat.le_trans l (Nat.pow_le_pow_right (by decide) (by omega : b≤b+n)))
  rcases Nat.eq_or_lt_of_le u with a|a <;> rcases Nat.eq_or_lt_of_le v with f|f
  · exact f.trans a.symm
  · rw [a,Nat.mod_self,Nat.mod_eq_of_lt f] at m;omega
  · rw [f,Nat.mod_self,Nat.mod_eq_of_lt a] at m;omega
  rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt f] at m

end Collatz.Width
