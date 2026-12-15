import Collatz.SharpCounter

/-!
# Chapter overview

The [counter](Chapter48.html) tells us when the shortcut
(`T`) first drops below its starting value. We want to
use it to check many starts together. If 64 low bits
are known, can we already tell who will still be waiting
at step 73? Which questions can the low bits never
answer on their own?

There are two ways to use a residue class. We might want
a theorem for **every** start in it. Or we might want
a fast computation for a **finite interval** inside it.
The distinction matters even for 64 bits. We will work
out both answers and give a test for the entire interval
using short tables (`DropScan.compact`).
-/

/-!
# The exact choices above a given low part

Write $v=x+2^d m$ (`DropScan.Lifted`). Every such $v$
has the same first $d$ parities. Let $h$ count their
odd inputs. Ask about a deadline $t\ge d$, $t>0$.
A growing prefix (`BandRecord.Growing`) has multiplier
strictly above one at every positive time.

* If the prefix fails to grow, all **sufficiently large**
  lifts drop. For $2\le d\le447$, the [counter](Chapter48.html)
  makes this valid for all lifts at least two.
* If it grows and $3^h>2^t$, **every** lift waits
  through $t$ (`DropScan.AllWait`). Even if all remaining
  inputs are even, the multiplier stays above one.
* If it grows and $3^h<2^t$, both outcomes occur on
  arbitrarily large lifts (`DropScan.mixed_iff`).

For the last alternative, prescribe all rises to keep
waiting and all falls to force a contraction. At a
sufficiently large start, the added ones cannot
prevent descent. No assumption about the other lifts
or their eventual behavior is needed.
-/

namespace Collatz.DropScan

open WordGrowth WordComparison BandRecord

variable {x v d i t h B : Nat}

def AllWait (d t x : Nat) := ∀ m, BeforeDrop (x+2^d*m) t

def CanWait (d t x : Nat) := ∀ B, ∃ v, B≤v ∧ Lifted d x v ∧ BeforeDrop v t

def CanDrop (d t x : Nat) := ∀ B, ∃ v, B≤v ∧ Lifted d x v ∧ ¬BeforeDrop v t

theorem above_power (b : 3^t<v) (p : BeforeDrop v t) : Growing t v := by
  intro i l h
  apply Nat.lt_of_le_of_ne _ (unequal h _)
  exact Nat.le_of_not_gt fun q => Nat.not_lt_of_ge (p _ l)
    (large_drop (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) l) b) q)

theorem can_wait_only (l : d≤t) (p : CanWait d t x) : Growing d x := by
  obtain ⟨v,b,e,w⟩ := p (3^t+1)
  intro i k s
  rw [← e.counts k]
  exact above_power b w _ (Nat.le_trans k l) s

theorem all_wait_sufficient (g : Growing d x) (b : 2^t<3^oddCount d x) :
    AllWait d t x := by
  intro m
  apply grows_above
  intro i k p
  rcases Nat.le_total i d with v|v
  · exact g.lift m _ v p
  apply Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) k) b)
  apply Nat.pow_le_pow_right (by decide)
  have e := oddCount_add d (i-d) (x+2^d*m)
  rw [Nat.add_sub_of_le v,(walk_lift d x m).2] at e
  omega

theorem can_drop (l : d≤t) (b : 3^oddCount d x<2^t) : CanDrop d t x := by
  intro B
  obtain ⟨v,u,q,e⟩ := extend d x (t-d) 0 (max B (3^t+1))
  refine ⟨v,by omega,q,?_⟩
  intro w
  have f := e (t-d) (Nat.le_refl _)
  rw [Nat.add_sub_of_le l,Nat.min_zero,Nat.add_zero] at f
  exact Nat.not_lt_of_ge (w t (Nat.le_refl _)) (large_drop (by omega) (by rwa [f]))

theorem can_wait (l : d≤t) (g : Growing d x) : CanWait d t x := by
  intro B
  obtain ⟨v,u,q,e⟩ := extend d x (t-d) (t-d) B
  refine ⟨v,u,q,grows_above ?_⟩
  intro i k p
  rcases Nat.le_total i d with z|z
  · rw [q.counts z]
    exact g _ z p
  have a := e (i-d) (by omega)
  rw [Nat.add_sub_of_le z,Nat.min_eq_left (by omega : i-d≤t-d)] at a
  have h : 2^i=2^d*2^(i-d) := by rw [← Nat.pow_add,Nat.add_sub_of_le z]
  rw [a,Nat.pow_add,h]
  rcases Nat.eq_zero_or_pos d with rfl|s
  · simpa [oddCount] using Nat.pow_lt_pow_left (by decide : 2<3) (Nat.ne_of_gt p)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (g d (Nat.le_refl _) s) (Nat.two_pow_pos _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) (i-d)))

theorem all_wait_iff (l : d≤t) (p : 0<t) :
    AllWait d t x ↔ Growing d x ∧ 2^t<3^oddCount d x := by
  refine ⟨fun w => ?_,fun h => all_wait_sufficient h.1 h.2⟩
  have a : CanWait d t x := by
    intro B
    refine ⟨_,Nat.le_trans (Nat.le_mul_of_pos_left B (Nat.two_pow_pos d))
      (Nat.le_add_left ..),⟨B,rfl⟩,w B⟩
  refine ⟨can_wait_only l a, Nat.lt_of_le_of_ne ?_ (unequal p _)⟩
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨v,_,⟨m,rfl⟩,u⟩ := can_drop l z 0
  exact u (w m)

theorem mixed_iff (l : d≤t) (p : 0<t) :
    (CanWait d t x ∧ CanDrop d t x) ↔ Growing d x ∧ 3^oddCount d x<2^t := by
  refine ⟨fun v => ⟨can_wait_only l v.1,?_⟩,fun v => ⟨can_wait l v.1,can_drop l v.2⟩⟩
  refine Nat.lt_of_le_of_ne (Nat.le_of_not_gt fun b => ?_) (Ne.symm (unequal p _))
  obtain ⟨u,_,⟨m,rfl⟩,e⟩ := v.2 0
  exact e (all_wait_sufficient (can_wait_only l v.1) b m)

end Collatz.DropScan
