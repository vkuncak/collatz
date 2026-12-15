import Collatz.QuietRise

/-!
# An entire class grows at every prefix

Fix a length $n$. Prescribe the low $b+1$ bits of an
exact start and the $n$ following observations of bit
$b$ to copy the rotated machine path. This determines
one class modulo $2^{b+1+n}$ by
[Chapter 53](Chapter53.html). For every start in
this class and every $1\le i\le n$ we have
$$
               \frac{T^i x}{x}>(11/10)^{qi/p}
$$
and bit $b$ stays clear through time $n$
(`Quiet.from_lap`). All these values exceed the start.
Individual steps can still go down.

## Exercise 58.1

**Statement.** How many steps and how many starting bits
suffice for a factor greater than $2^{qK}$, for $K>0$?

<details class="proof" markdown="1">
<summary>Solution</summary>

Use $n=8Kp$. Since $11^8>2\cdot10^8$, the displayed
lower bound at $i=n$ works. Take the least representative,
which is positive and has at most $b+1+8Kp$ bits
(`Quiet.Families.doublings`).

</details>

The **start can depend on the length**. The theorem
does not produce a single positive integer growing
forever. It also places no new lower bound above
$x^{\log_2 3}$ on unrestricted peaks.
-/

namespace Collatz.Quiet

open Wrap Digit Overflow

def Climb (b p q n x : Nat) : Prop :=
  0<x ∧ ZeroRun b n x ∧
    ∀ i, 0<i → i≤n → 11^(q*i)*x^p < 10^(q*i)*(walk i x)^p

def Families (b p q : Nat) : Prop :=
  ∀ n, ∃ s, 0<s ∧ s<2^(b+1+n) ∧ ∀ k, Climb b p q n (s+2^(b+1+n)*k)

variable {b p q n x r : Nat}

theorem no_at_zero (b p : Nat) : Overflow.count b p 0=0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Overflow.count,show machine b 0=0 by simp [machine,step,T],ih,lost,
      ite_eq_left (show T 0<2^b from Nat.two_pow_pos _)]

theorem from_lap (small : SmallError b) (pos : 0<p)
    (lap : orbit (machine b) p r=r) (hit : 0<Overflow.count b p r) :
    Families b p (Overflow.count b p r) := by
  have gain := lap_gain small pos lap ((hit_iff b p r).mp hit)
  obtain ⟨j,_,c⟩ := tilt (w:=b+1) lap pos
  let y := orbit (machine b) j r
  have lo : y<2^b := by
    have e : orbit (machine b) p y=y := (rotated lap j).1
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [← e,orbit_succ]
    exact lower
  have y0 : 0<y := by
    apply Classical.byContradiction
    intro hy
    have eq : y=0 := Nat.eq_zero_of_not_pos hy
    have a : Overflow.count b p y=Overflow.count b p r := (rotated lap j).2.2
    rw [eq,no_at_zero] at a
    omega
  intro n
  have good := Nat.lt_of_lt_of_le lo
    (Nat.pow_le_pow_right (j:=b+1) (by decide) (by omega))
  have init : seed b y n %2^(b+1) = y := by
    have e : shadow (b+1) n y (seed b y n) := by simpa using realize good n 0
    exact e 0 (by omega)
  have sp := Nat.lt_of_lt_of_le y0 (Nat.le_trans (Nat.le_of_eq init.symm) (Nat.mod_le _ _))
  refine ⟨seed b y n,sp,seed_lt ..,fun k => ?_⟩
  obtain ⟨z,eq⟩ := copy_all lo n k
  have xp := Nat.lt_of_lt_of_le sp (Nat.le_add_right _ (2^(b+1+n)*k))
  refine ⟨xp,z,fun i h a => steep gain ?_ xp h⟩
  rw [eq i a]
  exact c i

theorem Families.doublings (hp : 0<p) (a : Families b p q) {K : Nat} (kp : 0<K) :
    ∃ x, 0<x ∧ x<2^(b+1+8*K*p) ∧ ZeroRun b (8*K*p) x ∧
      2^(q*K)*x < walk (8*K*p) x := by
  obtain ⟨s,l,h,e⟩ := a (8*K*p)
  have climb : Climb b p q (8*K*p) s := by simpa using e 0
  refine ⟨s,l,h,climb.2.1,?_⟩
  have rise := climb.2.2 _ (Nat.mul_pos (Nat.mul_pos (by decide) kp) hp)
    (Nat.le_refl _)
  have high : 10^(8*K*p)*(2^K)^p ≤ 11^(8*K*p) := by
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _
  have low : 10^(q*(8*K*p))*(2^(q*K))^p ≤ 11^(q*(8*K*p)) := by
    rw [Nat.mul_comm q,Nat.pow_mul 10 _ q,Nat.pow_mul 11 _ q,
        Nat.mul_comm q K,Nat.pow_mul 2 K,← Nat.pow_mul (2^K),Nat.mul_comm q p,Nat.pow_mul _ p q]
    have h1 := Nat.pow_le_pow_left high q
    rw [Nat.mul_pow] at h1
    exact h1
  apply (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt hp)).mp
  rw [Nat.mul_pow]
  have h2 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (s^p) low) rise
  rw [Nat.mul_assoc] at h2
  exact Nat.lt_of_mul_lt_mul_left h2

end Collatz.Quiet
