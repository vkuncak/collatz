import Collatz.StreamClock

/-!
# Chapter overview

Squaring turns a description of $T^k$ into one of $T^{2k}$.
We have to feed the **output** of one copy to the other. The
copies execute the same program on different bits. Which parts
of the calculation can we share?

We first show how to compose two machines while they are still
reading a number. The two states can be replaced by one triple
(`Fusion.fuse`). Then we use the same idea when **all** the
input bits are available at once. The first half of the low bits
will tell us how to transform the second half (`Fusion.batch`).
These are two different circuit problems.
-/

/-!
# Combining two clocks and two carries

Let a state $a$ still have to compute $H^r(3^h u+c)$, where $H$
is the shortcut or ordinary map. The next machine is in a state
$b$ with parameters $s,j,e$. If $r>0$ then the first machine has
written nothing and the second is still at its start. Otherwise
the second can act directly on $3^h u+c$.

In either case add the two remaining times and the two rise
counts. The new carry is $3^j c+e$. This simply concatenates the
$h$ ternary digits of $c$ and the $j$ digits of $e$, preserving
leading zeros. The operation is associative. Its interpretation
as composition uses the condition on the two clocks.
-/

namespace Collatz.Fusion

open Collatz.Stream

def fuse (a b : State) : State :=
  ⟨a.r+b.r,a.h+b.h,3^b.h*a.c+b.c⟩

def Ready (a b : State) := a.r=0 ∨ b=start b.r

theorem assoc (a b c : State) : fuse (fuse a b) c = fuse a (fuse b c) := by
  simp only [fuse,Nat.add_assoc,Nat.pow_add,Nat.mul_add,State.mk.injEq]
  simp [Nat.mul_comm, Nat.mul_assoc]

theorem starts (a b : Nat) : fuse (start a) (start b)=start (a+b) := by
  simp [fuse,start]

theorem valid {a b : State} (ha : a.valid) (hb : b.valid) : (fuse a b).valid := by
  unfold State.valid at *
  have m := Nat.mul_le_mul_left (3^b.h) ha
  rw [Nat.mul_succ] at m
  simp only [fuse,Nat.pow_add]
  rw [Nat.mul_comm (3^a.h)]
  omega

theorem apply {a b : State} (ready : Ready a b) (slow : Bool) (u : Nat) :
    (fuse a b).value slow u=b.value slow (a.value slow u) := by
  rcases ready with zero | fresh
  · simp only [State.value,fuse,zero,orbit,Nat.zero_add,Nat.pow_add,Nat.mul_add]
    rw [Nat.mul_comm (3^a.h),Nat.mul_assoc,Nat.add_assoc]
  · cases b with
    | mk s h c =>
      change State.mk s h c=State.mk s 0 0 at fresh
      have := State.mk.inj fresh
      obtain ⟨_,rfl,rfl⟩ := this
      simp [State.value,fuse,orbit_add]

theorem waiting (slow : Bool) (k x d : Nat) :
    (scan slow k x d).dest.r=0 ∨ (scan slow k x d).width=0 := by
  induction d with
  | zero => exact Or.inr rfl
  | succ d ih =>
    simp only [scan,Edge.thenEdge]
    generalize scan slow k x d=e at *
    rcases ih with done|silent
    · simp [Stream.read,done]
    · simp only [Stream.read,silent,Nat.zero_add]
      split
      · exact Or.inl rfl
      split
      · exact Or.inr rfl
      split
      · split <;> simp_all
      · exact Or.inr rfl

theorem ready (slow : Bool) (k l x d : Nat) :
    let a := scan slow k x d
    Ready a.dest (scan slow l a.low a.width).dest := by
  intro a
  rcases waiting slow k x d with done|silent
  · exact Or.inl done
  · right
    unfold a
    rw [silent]
    rfl

/-!
# No loss at any prefix

Pause after reading $d$ low bits in the power with $k+l$ steps.
Alternatively read them in the first machine and pass **exactly
the bits it has written** to the second. This includes leading
zeros in a fixed-width block. The second machine has written the
same bits as the direct computation. Fusing the states gives
exactly the direct state, even when the first machine has not
finished its own steps.

We can prove this without reasoning separately about every
possible last step. The two constructions agree at **every** high
continuation. The uniqueness argument of [Chapter 64](Chapter64.html)
then recovers the output width and the two pieces at the cut.
-/

theorem identify {slow : Bool} {a b : Edge}
    (va : a.valid) (vb : b.valid) (e : ∀ u, a.value slow u=b.value slow u) : a=b := by
  have x := maximal va.1 vb.1 (both_parities slow a.dest) (l:=b.dest.value slow)
    (fun u _ => e u)
  have y := maximal vb.1 va.1 (both_parities slow b.dest) (l:=a.dest.value slow)
    (fun u _ => (e u).symm)
  have w := Nat.le_antisymm y x
  have d : a.dest=b.dest := by
    apply distinct (slow:=slow)
    apply normalized (f:=a.value slow) _ _ (both_parities _ _) (both_parities _ _)
    · exact ⟨_,_,va.1,fun _ _ => rfl⟩
    · exact ⟨_,_,vb.1,fun u _ => e u⟩
  have lo := e 0
  rw [Edge.value,Edge.value,d,w] at lo
  have low := Nat.add_right_cancel lo
  cases a
  cases b
  exact (Edge.mk.injEq ..).mpr ⟨w,low,d⟩

theorem composition (slow : Bool) (k l x d : Nat) :
    let a := scan slow k x d
    let b := scan slow l a.low a.width
    scan slow (k+l) x d = ⟨b.width,b.low,fuse a.dest b.dest⟩ := by
  intro a b
  have va : a.valid := scan_valid ..
  have vb : b.valid := scan_valid ..
  refine identify (slow:=slow) (scan_valid ..) ⟨vb.1,valid va.2 vb.2⟩ ?_
  intro u
  have tmp : (fuse a.dest b.dest).value slow u=b.dest.value slow (a.dest.value slow u) :=
    apply (ready slow k l x d) slow u
  rw [scan_value,orbit_add,← scan_value]
  change _ = b.low+2^b.width*(fuse a.dest b.dest).value slow u
  rw [tmp]
  change orbit (rule slow) l (a.value slow u)=b.value slow (a.dest.value slow u)
  unfold b
  rw [scan_value slow l,Nat.mod_eq_of_lt va.1]
  rfl

theorem square (slow : Bool) (k x d : Nat) :
    let a := scan slow k x d
    let b := scan slow k a.low a.width
    scan slow (2*k) x d = ⟨b.width,b.low,fuse a.dest b.dest⟩ := by
  rw [Nat.two_mul]
  exact composition ..

end Collatz.Fusion
