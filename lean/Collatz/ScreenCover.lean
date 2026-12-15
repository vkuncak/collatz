import Collatz.CountDeadline
import Collatz.TwoSided

/-!
# Chapter overview

A count can be far smaller to store than a list.
For convergence, though, a positive count often means
we still have to find the starts and continue their
trajectories. Can we **produce just those starts**,
with the value of the shortcut map (`T`) at which to
resume each one?

Let $N=2^k$. At $t=\lfloor 1.91k\rfloor$ steps the
parity words have a period of nearly $N^{1.91}$, far
larger than our input interval. We will see how to count
the starts below $N$ still waiting for a drop
(`DropScan.Waiting`), using four short lists. We can
output all of them too, without storing the outputs.
A second version trades time for less memory.

Three things have separate proofs. Lean checks why the
lists suffice and bounds their sizes. The algorithmic
analysis at the end explains how to process them in
streams. An external estimate on stopping times can
bound the number of outputs. The first two arguments
work even if the estimate is unavailable.
-/

/-!
# What if the date is very late?

An odd input gives a rise and an even input gives a fall.
Let $h_i$ be the number of rises in $i$ steps. We would
like to keep just the words with $3^{h_i}>2^i$ at
every positive time through $t$ (`DropScan.aboveLine`).
That test is exact for $2\le t\le447$ on our interval
with no further hypotheses.

For longer searches we first build a safe list.
Suppose $x\ge F\ge t$ has stayed at least $x$.
Then every output of a fall was at least $F$.
The [comparison for shifted values](Chapter48.html)
charges one unit for each fall. Writing $A=2(F+1)$,
it gives
$$
             (A-(i-h_i))\,2^i \le A\,3^{h_i}.
$$
This is our intermediate rule (`DropScan.paidLine`).
Since $i\le F$, it implies $2^i<2\cdot 3^{h_i}$.
Each selected positive start therefore stays strictly
above half its own value (`DropScan.half_value`).

These two properties make a useful specification
(`DropScan.Covers`). Include every start at least $F$
that is waiting, and require the half test of every
selected word. The starts below $F$ can be checked
separately.
-/

namespace Collatz.DropScan

open WordGrowth BandRecord

variable {i h x N D F t n a b : Nat} {P : Nat → Nat → Prop}

def halfLine (i h : Nat) := 2^i < 2*3^h
def aboveLine (i h : Nat) := 2^i < 3^h
def paidLine (F i h : Nat) := (2*(F+1)-(i-h))*2^i ≤ 2*(F+1)*3^h

instance : DecidableRel halfLine := fun _ _ => by unfold halfLine; infer_instance
instance : DecidableRel aboveLine := fun _ _ => by unfold aboveLine; infer_instance
instance (F : Nat) : DecidableRel (paidLine F) := fun _ _ => by unfold paidLine; infer_instance

def Covers (P : Nat → Nat → Prop) (F t : Nat) :=
  (∀ x, Waiting t x → F≤x → ∀ i≤t, 0<i → P i (oddCount i x)) ∧
  (∀ i h, i≤t → 0<i → P i h → halfLine i h)

theorem pays (e : Waiting t x) (sx : F≤x) (l : i≤t) :
    paidLine F i (oddCount i x) := by
  have g : Floor F i x := fun j k _ => Nat.le_trans sx (e.2 _ (by omega))
  have h := WordComparison.ratio (W:=1) g (by rw [Nat.one_mul];exact Nat.add_le_add_right (e.2 i l) 1)
  have p : falls i x=i-oddCount i x := by have := split_count i x; omega
  rwa [Nat.mul_one,p] at h

theorem paid_half (l : i≤F) (p : paidLine F i h) : halfLine i h := by
  have e := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (show F+1<2*(F+1)-(i-h) by omega) (Nat.two_pow_pos i)) p
  rw [Nat.mul_comm 2 (F+1),Nat.mul_assoc] at e
  exact Nat.lt_of_mul_lt_mul_left e

theorem paid_cover (l : t≤F) : Covers (paidLine F) F t :=
  ⟨fun _ w h _ p _ => pays w h p,fun _ _ p _ => paid_half (Nat.le_trans p l)⟩

theorem half_cover (l : t≤F) : Covers halfLine F t :=
  ⟨fun _ w h _ p _ => paid_half (Nat.le_trans p l) (pays w h p),fun _ _ _ _ r => r⟩

theorem above_cover (l : t≤447) : Covers aboveLine 0 t := by
  refine ⟨fun x w _ i p e => ?_,fun _ _ _ _ r => Nat.lt_of_lt_of_le r (by omega)⟩
  exact Nat.lt_of_le_of_ne (timely447 x w.1 i (by omega) (fun _ u => w.2 _ (by omega))) (unequal e _)

theorem half_value (p : halfLine i (oddCount i x)) (g : 0<x) : x<2*walk i x := by
  have h := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right p g)
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 2 (TwoSided.backward i x) :
      2*3^oddCount i x*x≤2*(2^i*walk i x))
  rw [Nat.mul_left_comm 2] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem above_exact (e : 2≤t) (l : t≤447) :
    (∀ i≤t, 0<i → aboveLine i (oddCount i x)) ↔ Waiting t x :=
  (waiting_iff e (fun v h i p => timely447 v h i (by omega))).symm

end Collatz.DropScan
