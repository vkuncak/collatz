import Collatz.QuietDrop

/-!
# What would a finite check have to do?

For any proposed $n$ it suffices to test exact starts
$2\le x\le 2^{b+1+n}+1$ (`Quiet.small_test`).
Take the smallest representative above one. Any strict
drop it makes by time $n$ transfers to the entire class
by the unshifted ratio inequality. So the deadline
gives a finite decision procedure (`Quiet.decision`).
The point is the equivalence with a familiar question
about exact trajectories. The full range is enormous.

For a small example, the 9-bit unsigned cycle starting at
47 lifts to
$$
          6291503\ \xrightarrow{\ 14\text{ steps of }T\ }\ 22674991 .
$$
Both endpoints leave remainder 47 modulo 512. All
15 entries have bit 8 clear (`Quiet.exact9`).
This single exact calculation implies unbounded growth
on such segments.

**Open question.** Is there a uniform first-drop or
bit-63 deadline for arbitrary positive starts above one?
In particular, is there any run with bit 63 clear
that returns to a larger value with the same low 64 bits?
-/

namespace Collatz.Quiet

open Digit Overflow

def ShortTest (b n : Nat) : Prop :=
  ∀ x>1, x≤2^(b+1+n)+1 → ZeroRun b n x → ∃ i≤n, walk i x<x

variable {b n x : Nat}

theorem representative {d : Nat} (dp : 0<d) (h : 1<x) :
    ∃ y>1, y≤d+1 ∧ y≤x ∧ y%d=x%d := by
  obtain ⟨s,sp,e,l,g⟩ := smallest (x:=x-1) (by omega) dp
  refine ⟨s+1,by omega,by omega,by omega,?_⟩
  rw [Nat.add_mod,g,← Nat.add_mod,show x-1+1=x by omega]

theorem small_test : ShortTest b n ↔ Test b n := by
  refine ⟨?_,fun a _ h _ z => a _ h z⟩
  intro a v p z
  obtain ⟨s,sp,e,l,g⟩ := representative (Nat.two_pow_pos (b+1+n)) p
  obtain ⟨zs,r⟩ := least_ratio z l g
  obtain ⟨i,h,c⟩ := a s sp e zs
  have t := Nat.lt_of_le_of_lt (r i h) (Nat.mul_lt_mul_of_pos_left c (by omega))
  rw [Nat.mul_comm v s] at t
  exact ⟨i,h,Nat.lt_of_mul_lt_mul_left t⟩

theorem decision (hb : 0<b) (small : SmallError b) :
    Ends b ↔ ShortTest b (7*(2^b+1)+1) :=
  (explicit_test hb small).trans small_test.symm

theorem exact9 :
    ZeroRun 8 14 6291503 ∧ walk 14 6291503 = 22674991 ∧
    6291503%512=47 ∧ 22674991%512=47 := by
  unfold ZeroRun
  decide +kernel

theorem nine : Wraps 8 := by
  refine ⟨47,14,?_,?_,?_⟩ <;> decide +kernel

end Collatz.Quiet
