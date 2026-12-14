import Collatz.NewStates

/-!
# Turn the table around

We have been following each start. Now fix a possible
destination $y$ and ask how small a starting interval could
have reached it in at most $t$ steps. There are two ways to
arrive in one more step. One can halve $2y$ or, only if
$y\equiv 2\bmod 3$, one can rise from $(2y-1)/3$.

Keep a number $U_t(y)$, initially one. At each step take
the largest of one, half the previous number at $2y$ and,
when allowed, three halves of the previous number at the
odd predecessor. These are exactly the choices of forward
multiplier, including the empty path. The integer
`FirstRows.profile` stores $P_t=2^t U_t$.

For any $N$ divisible by $2^t$, we will see that $y$ occurs
in the table (`FirstRows.seen`) exactly when $y<N U_t(y)$.
The multiplier test is exact **including** the additive
corrections. Try $t=1$ and $N=8$. The extra values are
8 and 11, the elements of $[8,12)$ congruent to 2 modulo 3.
-/

namespace Collatz.FirstRows

def prior (y : Nat) := 2*(y/3)+1

def profile : Nat → Nat → Nat
  | 0, _ => 1
  | t+1, y => max (2^(t+1)) (max (profile t (2*y))
      (if y%3 = 2 then 3*profile t (prior y) else 0))

theorem preimages (x y : Nat) : T x=y ↔ x=2*y ∨ y%3=2 ∧ x=prior y := by
  unfold T prior
  split <;> omega

theorem seen_succ (N t y : Nat) :
    y ∈ seen T N (t+1) ↔ y<N ∨
    2*y ∈ seen T N t ∨ y%3=2 ∧ prior y ∈ seen T N t := by
  simp only [all_seen]
  constructor
  · rintro ⟨x,_|i,p,q,e⟩
    · exact Or.inl (e ▸ p)
    rw [orbit_succ,preimages] at e
    rcases e with h | ⟨m,h⟩
    · exact Or.inr (Or.inl ⟨x,i,p,by omega,h⟩)
    exact Or.inr (Or.inr ⟨m,x,i,p,by omega,h⟩)
  rintro (lt|⟨x,i,p,q,e⟩|⟨m,x,i,p,q,e⟩)
  · exact ⟨y,0,lt,Nat.zero_le _,rfl⟩
  · exact ⟨x,i+1,p,by omega,by rw [orbit_succ,preimages]; exact Or.inl e⟩
  exact ⟨x,i+1,p,by omega,by rw [orbit_succ,preimages]; exact Or.inr ⟨m,e⟩⟩

theorem profile_exact (t M y : Nat) :
    y ∈ seen T (M*2^t) t ↔ y < M * profile t y := by
  induction t generalizing M y with
  | zero =>
    simp [all_seen,profile,orbit]
  | succ t ih =>
    rw [seen_succ,show M*2^(t+1)=(2*M)*2^t by rw [Nat.pow_succ]; ac_rfl,
      ih,ih,profile,← Nat.mul_max_mul_left,← Nat.mul_max_mul_left,
      Nat.pow_succ',Nat.mul_left_comm M, Nat.mul_assoc 2 M, Nat.mul_assoc 2 M,
      Nat.mul_assoc 2 M]
    split
    · rw [Nat.mul_left_comm M 3]
      unfold prior
      omega
    · simp only [Nat.mul_zero]
      omega

/-!
## One period suffices

The even predecessor preserves ternary precision. The odd
predecessor costs one ternary digit, which also tells us
whether we are allowed to use it. Thus $U_t$ has period
$3^t$ (`FirstRows.profile_period`). That need not be the
least possible period for a particular test.
-/

theorem profile_bounds (t y : Nat) :
    2^t ≤ profile t y ∧ profile t y ≤ 3^t := by
  induction t generalizing y with
  | zero => simp [profile]
  | succ t ih =>
    have h := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
    have a := (ih (2*y)).2
    have b := (ih (prior y)).2
    rw [profile,Nat.pow_succ,Nat.pow_succ]
    split <;> omega

private theorem periodic {f : Nat → Nat} {m : Nat}
    (h : ∀ y, f (y+m)=f y) (a n : Nat) : f (a+m*n)=f a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

theorem profile_period (t y : Nat) :
    profile t (y+3^t) = profile t y := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
    rw [profile,profile,Nat.pow_succ 3,
      show (y+3^t*3)%3=y%3 by omega,
      show 2*(y+3^t*3)=2*y+3^t*6 by omega,periodic ih,
      show prior (y+3^t*3)=prior y+3^t*2 by unfold prior; omega,periodic ih]

theorem profile_mod (t y : Nat) : profile t (y%3^t)=profile t y := by
  exact (periodic (profile_period t) (y%3^t) (y/3^t)).symm.trans (congrArg (profile t) (Nat.mod_add_div _ _))

end Collatz.FirstRows
