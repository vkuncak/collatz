import Collatz.RecordSearch

/-!
# Chapter overview

What is the largest value reached by a 64-bit start
through 73 steps? The starting band is $2^{63}\le
x<2^{64}$. An odd step of the shortcut (`T`) already
includes division by two. A fall (`WordGrowth.falls`)
takes an even input to half its value.

[Chapter 4](results.html#r-maximum-64) found the answer
by testing 37,694 possible starts with a compiled check.
Look at the winner again. It has just **two** falls.
Can the positions of those two falls certify the whole
answer? We will use the timing bound of [Chapter 46](Chapter46.html)
and a list of 71 residues. The new proof uses kernel
reduction throughout. It also determines exactly which
table sizes give the same peak.

We will certify the value both at time 73 (`WordGrowth.M`)
and over all times through 73 (`WordComparison.runningMax`).
A bound on this short interval does not tell us how
long any of these starts takes to reach 1.
-/

/-!
# Shift the input by one

Pick $r$ with $3r\equiv1\pmod{2^s}$. Compute a
correction $C$ for the first $s$ steps by recursion
on the parity word (`FallResidue.fallSum`). Start at
zero for the empty word. Put a rise **in front** of
a word and the correction becomes $2rC$. Put a fall
in front and it becomes $1+2C$.

To see the point, put $w=x+1$. A rise gives
$2(Tx+1)=3w$ and a fall gives $2(Tx+1)=w+1$.
Induction yields
$$
                 w+C\equiv0\pmod{2^s}.
$$
This is the shifted form of the classical
[parity coding](related-work.html#lit-parity).

A lone fall with $i$ preceding rises contributes
$(2r)^i$. For two falls write $i,j$ for the numbers
of rises preceding the first and second. They can
be equal. Their combined correction is
$$
                 (2r)^i+2(2r)^j.
$$
The first fall supplies that extra factor of two
in the second term (`FallResidue.sum_pair`).
-/

namespace Collatz.FallResidue

open WordGrowth

variable {r x t i j n v D N k y : Nat}

def fallSum (r : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => if x%2=0 then 1+2*fallSum r n (T x) else (2*r)*fallSum r n (T x)

theorem scaled_word (s : Nat) (h : 3*r=1+2^t*s) (x : Nat) :
    2^t ∣ x+1+fallSum r t x := by
  induction t generalizing x s with
  | zero => simp
  | succ t ih =>
    have e : 3*r=1+2^t*(2*s) := by rwa [← Nat.mul_assoc,← Nat.pow_succ]
    have a := ih _ e (T x)
    rw [fallSum]
    split
    next g =>
      have c : x+1+1=2*(T x+1) := by rw [T,ite_eq_left g];omega
      rw [← Nat.add_assoc,c,← Nat.mul_add,Nat.pow_succ']
      exact Nat.mul_dvd_mul_left _ a
    next g =>
      have c : 2*(T x+1)=3*(x+1) := by rw [T,ite_eq_right g];omega
      have m := Nat.mul_dvd_mul_left 2 (Nat.dvd_mul_left_of_dvd a r)
      rw [← Nat.pow_succ',← Nat.mul_assoc,Nat.mul_add,
          Nat.mul_comm 2 r,Nat.mul_assoc r 2,c,← Nat.mul_assoc r 3,
          Nat.mul_comm r 3,h,Nat.add_mul,Nat.one_mul,Nat.add_right_comm,
          Nat.mul_comm r 2] at m
      exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ s) (x+1))).mpr m

theorem falls_first (x t : Nat) :
    falls (t+1) x=(1-x%2)+falls t (T x) := by
  rw [Nat.add_comm t,falls_add]
  rfl

theorem sum_zero (r : Nat) (z : falls t x=0) : fallSum r t x=0 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [falls_first] at z
    rw [fallSum,ite_eq_right (by omega),ih (by omega : falls t (T x)=0),Nat.mul_zero]

theorem sum_single (r : Nat) (z : falls t x=1) : ∃ i<t, fallSum r t x=(2*r)^i := by
  induction t generalizing x with
  | zero => have := split_count 0 x;omega
  | succ t ih =>
    rw [falls_first] at z
    rw [fallSum]
    split
    · refine ⟨0,by omega,?_⟩
      rw [sum_zero r (by omega : falls t (T x)=0),Nat.mul_zero,Nat.add_zero,Nat.pow_zero]
    obtain ⟨i,p,e⟩ := ih (by omega : falls t (T x)=1)
    exact ⟨i+1,by omega,by rw [e,Nat.pow_succ']⟩

theorem sum_pair (r : Nat) (z : falls t x=2) :
    ∃ i j, i≤j ∧ j+1<t ∧ fallSum r t x=(2*r)^i+2*(2*r)^j := by
  induction t generalizing x with
  | zero => have := split_count 0 x;omega
  | succ t ih =>
    rw [falls_first] at z
    rw [fallSum]
    split
    · obtain ⟨j,p,e⟩ := sum_single r (by omega : falls t (T x)=1)
      exact ⟨0,j,by omega,by omega,by rw [e,Nat.pow_zero]⟩
    obtain ⟨i,j,p,q,e⟩ := ih (by omega : falls t (T x)=2)
    refine ⟨i+1,j+1,by omega,by omega,?_⟩
    rw [e,Nat.mul_add,Nat.pow_succ',Nat.pow_succ',Nat.mul_left_comm (2*r) 2]

end Collatz.FallResidue
