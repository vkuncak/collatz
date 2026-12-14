import Collatz.BestSource
import Collatz.RecordCompanion

/-!
# A finite test for each prefix

Is there a version we can check at a given time? Write
$P_t(y)$ for the integer `FirstRows.profile` from
[Chapter 13](results.html#r-inverse-profile). This is
$2^t$ times the largest multiplier of any path reaching
$y$ in **at most** $t$ steps, including the empty path.
There is no restriction on the size of the starting
value. An inverse recursion computes $P_t$.

The actual path from $x$ is one candidate at time $t$,
so $P_t(T^t(x))\ge 3^{h_t(x)}$. The finite test
(`Multiplier.passes`) asks for equality. A globally best
start passes at every time. In this test we allow ties
and ignore longer paths.

**Theorem.** An escaping trajectory exists if and only
if some positive start passes at every time.
Equivalently, all trajectories are bounded if and only
if for every positive $x$ some $t$ gives
$$
 P_t(T^t(x))>3^{h_t(x)}.
$$
The potentially different start supplied by the
previous lesson is essential to the forward implication.
A single failure of the test does not prove that the
tested start is bounded.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

def passes (x t : Nat) := profile t (walk t x)=3^oddCount t x

instance (x t : Nat) : Decidable (passes x t) := by unfold passes;infer_instance

theorem profile_ge (x t : Nat) : 3^oddCount t x ≤ profile t (walk t x) := by
  obtain ⟨w,l,p⟩ := path_word x t
  have h := p.root.profile_le
  rw [← path_count p,l] at h
  exact h

theorem profile_attained (t y : Nat) :
    ∃ v s, s≤t ∧ walk s v=y ∧ 2^t * 3^oddCount s v=2^s*profile t y := by
  obtain ⟨w,l,p,e⟩ := profile_witness t y
  obtain ⟨v,a⟩ := p.line
  exact ⟨v,w.length,l,a.orbit_eq,by rw [path_count a,e]⟩

theorem Best.passes_all {x : Nat} (p : Best x) (t : Nat) : passes x t := by
  obtain ⟨v,s,_,e,w⟩ := profile_attained t (walk t x)
  have q := p.compare e
  rw [Nat.mul_comm, w, Nat.mul_comm (3^oddCount t x)] at q
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left q (Nat.two_pow_pos _)) (profile_ge ..)

theorem passes_escape {x : Nat} (u : ∀ t, passes x t) : Escapes T x := by
  have f (t : Nat) : 2^t ≤ 3^oddCount t x :=
    Nat.le_trans (profile_bounds _ _).1 (Nat.le_of_eq (u t))
  apply above_one_escape _ f
  cases x with
  | zero => have := f 1;contradiction
  | succ => omega

theorem passes_component (z : Nat) :
    Escapes T z ↔ ∃ x, Meet T z x ∧ ∀ t, passes x t := by
  constructor
  · intro h
    obtain ⟨x,e,p,_⟩ := best_source h
    exact ⟨x,e,p.passes_all⟩
  rintro ⟨x,e,p⟩
  exact e.escapes (passes_escape p)

theorem passes_iff : (∃ z, Escapes T z) ↔ ∃ x, 0<x ∧ ∀ t, passes x t := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨x,_,p,_⟩ := best_source h
    exact ⟨x,p.positive,p.passes_all⟩
  rintro ⟨x,_,p⟩
  exact ⟨x,passes_escape p⟩

theorem bounded_iff :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔
    ∀ x, 0<x → ∃ t, 3^oddCount t x < profile t (walk t x) := by
  constructor
  · intro b x _
    obtain ⟨B,c⟩ := b x
    apply Classical.byContradiction
    intro no
    have g : ∀ t, passes x t := fun t => Nat.le_antisymm
      (Nat.le_of_not_gt (fun h => no ⟨t,h⟩)) (profile_ge ..)
    obtain ⟨n,e⟩ := passes_escape g B
    exact Nat.not_lt_of_ge (c n) (e n (Nat.le_refl _))
  intro f x
  apply FallClock.repeat_bounded
  apply Classical.byContradiction
  intro n
  have a : Escapes T x := (escapes_iff_no_repeat T x).mpr n
  obtain ⟨v,p,c⟩ := passes_iff.mp ⟨x,a⟩
  obtain ⟨t,r⟩ := f v p
  exact Nat.not_lt_of_ge (Nat.le_of_eq (c t)) r

/-!
## A loss persists

The new last step can be appended to any rival. Thus
once the actual multiplier falls short of the best one,
it stays strictly behind at every later time. The sets
of sources passing the test decrease, even though the
targets keep changing. The inverse profile also supplies
a rival that can be followed forward and checked.
-/

theorem next_profile (x t : Nat) :
    3^(walk t x%2)*profile t (walk t x) ≤ profile (t+1) (walk (t+1) x) := by
  have e : T (walk t x)=walk (t+1) x := (orbit_succ T t x).symm
  rw [profile]
  rcases (preimages _ _).mp e with a|⟨u,a⟩
  · rw [a,show 2*walk (t+1) x%2=0 by omega,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · have o : walk t x%2=1 := by unfold prior at a;omega
    rw [o,a,ite_eq_left u]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem persists {x t : Nat} (e : 3^oddCount t x < profile t (walk t x)) :
    3^oddCount (t+1) x < profile (t+1) (walk (t+1) x) := by
  rw [InverseTime.last_count,Nat.pow_add,Nat.mul_comm]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left e (Nat.pow_pos (by decide)))
    (next_profile x t)

theorem passes.prefix {x i t : Nat} (p : passes x t) (l : i≤t) : passes x i := by
  induction l with
  | refl => exact p
  | step h ih =>
    apply ih
    apply Nat.le_antisymm _ (profile_ge ..)
    apply Nat.le_of_not_gt
    intro c
    exact Nat.not_lt_of_ge (Nat.le_of_eq p) (persists c)

theorem witness_of_loss {x t : Nat} (p : ¬passes x t) :
    ∃ v s, s≤t ∧ walk s v=walk t x ∧ 3^oddCount t x*2^s < 3^oddCount s v*2^t := by
  obtain ⟨v,s,l,e,w⟩ := profile_attained t (walk t x)
  refine ⟨v,s,l,e,?_⟩
  rw [Nat.mul_comm (3^oddCount s v),w,Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_le_of_ne (profile_ge ..) (fun a => p a.symm)) (Nat.two_pow_pos s)

/-!
## Exercise 19.2

**Statement.** Test the source 15 at time six. The
individual path has multiplier $81/64>1$ and has stayed
strictly above 15. Find a better path without following
any trajectory beyond six steps.

<details class="proof" markdown="1">
<summary>Solution</summary>

The two paths are
$$
\begin{aligned}
 15&\to23\to35\to53\\
   &\to80\to40\to20,\\
 7&\to11\to17\to26\\
  &\to13\to20.
\end{aligned}
$$
They have the same four rises, but the path from 7
uses a step less. Its multiplier is $81/32$. The actual
integer scores at deadline six are 81 and 162.
The second is the maximum.

</details>

This example is also the excluded first double fall
from [Chapter 18](results.html#r-record-fall).
A different type of failure occurs for 95. At time
seven the source 31 reaches the same value 182 with
one more rise. We will see why this too yields a
shorter arrival with the original number of rises.
-/

theorem path_examples :
    walk 6 15=20 ∧ oddCount 6 15=4 ∧ walk 5 7=20 ∧ oddCount 5 7=4 ∧
    profile 6 20=162 ∧ (∀ i : Fin 6, passes 15 i.val) ∧ ¬passes 15 6 ∧
    walk 7 95=182 ∧ oddCount 7 95=5 ∧ walk 7 31=182 ∧ oddCount 7 31=6 ∧
    profile 7 182=729 ∧ ¬passes 95 7 := by decide +kernel

end Collatz.Multiplier
