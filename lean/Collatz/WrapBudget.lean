import Collatz.WrapWide
import Collatz.WrapWord
import Collatz.SharpFarey

/-!
# Which words are worth testing at 64 bits?

A wrap **loses** height. In a cycle all entries are below
$2^{63}$. At an odd input $x$ in that range a wrap leaves
$$
       (3x+1-2^{64})/2\ \le\ (x-1)/2.
$$
Count only the odd steps that **do not** wrap (`Wrap.rises`).
Suppose a 64-bit trajectory never exits. From any of its states
below $2^{63}$ write $x$ for the start, $y$ for the endpoint
after $t$ steps and $r$ for this reduced count.
Since every state is above $2^{32}$, the extra 1 at each
unwrapped odd step is small. With $A=3\cdot2^{32}$,
$$
       (A-t)2^t y\le A3^r x
$$
for $t\le A$ (`Wrap.expense`). Think of spending one unit of
$A$ per step to absorb the addition. At an unwrapped odd input
we use $(a-1)(3x+1)\le a\cdot3x$ for $1\le a\le A$.
-/

namespace Collatz.Wrap

open ResidueProduct

def up (x : Nat) := if x%2=1 ∧ T x < 2^63 then 1 else 0

def rises : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => up x + rises t (step 64 x)

theorem up_le {x : Nat} (size : x < 2^63) :
    up x ≤ x%2 ∧
    (up x = x%2 → 3^(up x)*x ≤ 2*step 64 x) ∧
    2*step 64 x ≤ 3^(up x)*x+up x := by
  by_cases p : x%2=0
  · have l : x/2 < 2^63 := by omega
    simp [step,up,T,p,Nat.mod_eq_of_lt l]
    omega
  by_cases u : (3*x+1)/2 < 2^63
  · simp [step,up,T,u,show x%2=1 by omega,Nat.mod_eq_of_lt u]
    omega
  have r : (3*x+1)/2%2^63 = (3*x+1)/2-2^63 := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp [step,up,T,u,show x%2=1 by omega,r]
  omega

theorem weight {x t : Nat} (size : x < 2^63) :
    rises t x ≤ ones (parities 64 t x) ∧
    (rises t x = ones (parities 64 t x) →
      3^(rises t x)*x ≤ 2^t * orbit (step 64) t x) := by
  induction t generalizing x with
  | zero => simp [rises,parities,ones,orbit]
  | succ t ih =>
    have eq : ones (parities 64 (t+1) x) = x%2 + ones (parities 64 t (step 64 x)) := by
      by_cases h : x%2=1
      · simp [ones,parities,h,Nat.add_comm]
      · simp [ones,parities,show x%2=0 by omega]
    rw [eq,rises,orbit]
    obtain ⟨a,b,_⟩ := up_le size
    obtain ⟨c,d⟩ := ih (x:=step 64 x) lower
    refine ⟨by omega,fun s => ?_⟩
    rw [Nat.add_comm (up x),Nat.pow_add,Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (b (by omega))) ?_
    rw [Nat.mul_left_comm _ 2]
    exact Nat.mul_le_mul_left _ (d (by omega))

def budget : Nat := 3*2^32

theorem local_cost {x a : Nat} (size : x < 2^63) (lo : 2^32 < x) (lim : a ≤ budget) :
    (a-1)*(2*step 64 x) ≤ a*(3^up x*x) := by
  have h := (up_le size).2.2
  refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
  unfold budget at lim
  unfold up
  split
  · cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.succ_sub_one,Nat.mul_add,Nat.mul_one,Nat.pow_one,Nat.succ_mul]
      omega
  · simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero]
    exact Nat.mul_le_mul_right _ (by omega)

theorem expense {x : Nat} (size : x < 2^63) (bad : ¬ Stops 64 x) (t : Nat) {A : Nat} (lim : A ≤ budget) :
    (A-t)*(2^t * orbit (step 64) t x) ≤ A*(3^rises t x*x) := by
  induction t generalizing x A with
  | zero => simp [orbit,rises]
  | succ t ih =>
    have b : ¬ Stops 64 (step 64 x) := fun ⟨n,l⟩ => bad ⟨n+1,l⟩
    have h := ih lower b (Nat.le_trans (Nat.sub_le A 1) lim)
    have e := local_cost size (lower_limit bad 0) lim
    have s := Nat.mul_le_mul_left (3^rises t (step 64 x)) e
    rw [Nat.mul_left_comm _ (A-1),Nat.mul_left_comm _ 2,Nat.mul_left_comm _ A,
      Nat.mul_left_comm (A-1) 2] at s
    rw [orbit,rises,Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (A-(t+1)) 2,
      Nat.add_comm (up x),Nat.pow_add,Nat.mul_assoc _ (3^up x) x,show A-(t+1)=A-1-t by omega]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 h) s

/-!
## Why the odd count must be higher than usual

For $1\le t\le125\,742$, a [power comparison](Chapter48.html)
(`DropScan.local_pair`) shows that either $3^r>2^t$ or
$3^r\le(99\,999/100\,000)2^t$. Since
$100\,000\cdot125\,742<A$, a return to the original height or
higher forces $3^r>2^t$ (`Wrap.profitable`).

A closed path in this range must have a wrap. Otherwise
$2^t x=3^r x+C$ with $C\ge0$, which is impossible.
The full odd count $h$ therefore satisfies **$3^h>3\cdot2^t$**
(`Wrap.cycle_count`). This cuts down the search. It does not
exclude every period up to 125,742.
-/

theorem profitable {x t : Nat} (size : x < 2^63) (bad : ¬ Stops 64 x)
    (pos : 0<t) (short : t ≤ 125742) (ge : x ≤ orbit (step 64) t x) :
    2^t < 3^rises t x := by
  have a := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ge)) (expense size bad t (Nat.le_refl _))
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at a
  have p : 2^32 < x := lower_limit bad 0
  have s := Nat.le_of_mul_le_mul_right a (by omega)
  have low := Nat.le_trans (Nat.mul_le_mul_right (2^t)
    (show budget-125742 ≤ budget-t by omega)) s
  unfold budget at low
  rcases DropScan.local_pair (h:=rises t x) pos short with v|v <;> have := Nat.two_pow_pos t <;> omega

theorem cycle_count {x t : Nat} (size : x < 2^63) (bad : ¬ Stops 64 x)
    (pos : 0<t) (short : t ≤ 125742) (loop : orbit (step 64) t x = x) :
    3*2^t < 3^ones (parities 64 t x) := by
  have a := profitable size bad pos short (Nat.le_of_eq loop.symm)
  have p : 2^32 < x := lower_limit bad 0
  obtain ⟨b,c⟩ := weight (t:=t) size
  have le : rises t x + 1 ≤ ones (parities 64 t x) := by
    apply Nat.le_of_not_gt
    intro h
    have r := c (by omega)
    rw [loop] at r
    have := Nat.le_of_mul_le_mul_right r (by omega)
    omega
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0<3) le)
  rw [Nat.pow_succ']
  exact Nat.mul_lt_mul_of_pos_left a (by decide)

end Collatz.Wrap
