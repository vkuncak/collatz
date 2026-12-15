import Collatz.SingleCutoff

/-!
# A shift of half the period flips the answer

Try six steps. Here $r=3$. A table with 40 rows
has $m=5$ and a unique miss at height 152. Add
32 rows, so $m$ changes to 9. Now every visit is
covered. We can repeat the example as far out as
we like by adding 64 rows to both tables.

In general write $n=r+3$. Choose arbitrarily large
$m$ with $3^r m\equiv7\bmod8$. Use $m\equiv7$ when
$r$ is even and $m\equiv5$ otherwise. Changing $m$
by four times **any odd number** changes the product
to 3 modulo eight. Thus adding an odd multiple of
$2^{n-1}$ changes $Q_n$ from one to zero at these
cutoffs.

A proposed period $p$ that is not divisible by $2^n$
has some multiple of exactly this form. By repeating
the proposed shift, the answers should agree beyond
some threshold. Taking the two cutoffs past that
threshold gives a contradiction (`Multiplier.LevelPeriod`).
-/

namespace Collatz.Multiplier

variable {n p r u : Nat}

theorem opposite_costs (l : 2≤r) (g : u%2=1) (B : Nat) :
    ∃ N, B≤N ∧ extraRows N (r+3)=1 ∧ extraRows (N+2^(r+2)*u) (r+3)=0 := by
  obtain ⟨m,b,h,q⟩ : ∃ m, B≤m ∧ 3^r*m%8=7 ∧ 3^r*(m+4*u)%8=3 := by
    rcases three_eight r with e|e
    · refine ⟨8*B+7,by omega,?_,?_⟩ <;> rw [Nat.mul_mod,e] <;> omega
    refine ⟨8*B+5,by omega,?_,?_⟩ <;> rw [Nat.mul_mod,e] <;> omega
  refine ⟨2^r*m,Nat.le_trans b (Nat.le_mul_of_pos_left m (Nat.two_pow_pos _)),?_,?_⟩
  · rw [eight_cost l,ite_eq_left h]
  rw [Nat.pow_add 2 r 2,Nat.mul_assoc,← Nat.mul_add,eight_cost l]
  exact ite_eq_right (by change 3^r*(m+4*u)%8≠7;omega)

theorem zero_allowance_period (l : 5≤n) :
    LevelPeriod n 0 (2^n) ∧ ∀ p, LevelPeriod n 0 p → 2^n ∣ p := by
  obtain ⟨r,w⟩ := Nat.exists_eq_add_of_le (show 3≤n by omega)
  rw [Nat.add_comm] at w
  subst n
  refine ⟨level_period ..,fun p h => ?_⟩
  rcases odd_multiple (r+2) p with z|⟨i,u,g,e⟩
  · exact z
  obtain ⟨B,f⟩ := h.multiple i
  obtain ⟨N,b,v,j⟩ := opposite_costs (show 2≤r by omega) g B
  have q := f N b
  rw [e,j,v] at q
  omega

theorem every_period (l : 5≤n) :
    CostPeriod n (2^n) ∧ ∀ p, CostPeriod n p → 2^n ∣ p := by
  refine ⟨⟨3^n,fun _ h => late_period h⟩,fun p h => ?_⟩
  obtain ⟨B,f⟩ := h
  exact (zero_allowance_period l).2 p ⟨B,fun N u => by rw [f N u]⟩

/-!
# At most four steps

The [word bound](results.html#r-worst-51)
through time 51 is more than we need here.
Restrict its contraction check to time four.
The largest tag then is zero by direct kernel
calculation. Thus all tables predict every visit
by its date through step four.
-/

theorem first_four (n N : Nat) (h : n≤4) : extraRows N n=0 := by
  have e : ReturnByContraction 4 := fun x i b => return51 x i (by omega)
  have a := through_return e N
  rw [show tag (errorWord 4)=0 by decide +kernel] at a
  exact Nat.eq_zero_of_le_zero (Nat.le_trans (extra_time h) a)

/-!
# What this does and does not resolve

The [earlier test for an allowance](results.html#r-allowance-period)
still proves the full period at the first failure for
**positive** numbers of extra rows. Here
the zero allowance needs the full period at every horizon
from five on. This strengthens the conclusion for the
cost $Q_n$ itself, since a period for the cost also
preserves the answer to every threshold test.

The classification rules out computing this answer from
fewer than $n$ low bits of $N$ alone, even beyond an
arbitrarily large fixed cutoff. It gives no lower bound
on the running time of an algorithm that reads $N$.

**Open question** When $b>0$, does the test $Q_n(N)>b$
also keep the full period at every horizon after its
first failure on arbitrarily large tables?

## Exercise 42.1

**Statement.** Row 55 reaches 71 in six steps.
Why is this not a miss in the 56-row table?

<details class="proof" markdown="1">
<summary>Solution</summary>

We have $r=3$, $m=7$. Its own four rises give the
estimate $\lfloor64\cdot71/81\rfloor=56$. But 27
also reaches 71, in five steps with the same four
rises. That estimate is only 28. Here $H=4$ instead
of the limiting $r+2=5$.

</details>

## Exercise 42.2

**Statement.** Does the period theorem say every
pair of large cutoffs differing by half a period
gives different answers?

<details class="proof" markdown="1">
<summary>Solution</summary>

No. At six steps the cutoff pairs $64j$ and $64j+32$
both have zero cost by the criterion for $r=3$.
One family of disagreements as far out as we please
already rules out this shift as an eventual period.

</details>
-/

theorem six_steps (j : Nat) :
    extraRows (40+64*j) 6=1 ∧ extraRows (72+64*j) 6=0 ∧
    extraRows (64*j) 6=0 ∧ extraRows (64*j+32) 6=0 := by
  have f := eight_cost (show 2≤3 by decide)
  rw [show 40+64*j=2^3*(5+8*j) by omega,show 72+64*j=2^3*(9+8*j) by omega,
    show 64*j+32=2^3*(4+8*j) by omega,show 64*j=2^3*(8*j) by omega,
    f,f,f,f]
  simp only [show 3^3=27 by decide]
  split <;> split <;> split <;> split <;> omega

end Collatz.Multiplier
