import Collatz.StreamFullCut
import Collatz.StreamSize

/-!
# Even a guessing machine pays for every column

Count the columns (`Basin.profiles`) with the same arithmetic
state as the [forward computer](Chapter64.html). The remaining
time is known at the cut, so use a common clock field.

Let a machine guess its state at this cut. The pairs of low and
high parts accepted through this state have to form a rectangle.
The test chosen for each column gives one accepted pair. Two
different pairs cannot go in the same rectangle. At least one
of the two crossed pairs fails by the slope comparison.
Conversely, one rectangle per column suffices. Thus the number
of columns is also the **exact minimum number of rectangles**
for the finite table with $t$ high bits once $t$ is large enough.
-/

namespace Collatz.Basin

def profile (d x : Nat) : Stream.State := ⟨0,oddCount d x,walk d x⟩

def profiles (d : Nat) := Stream.uniqueRows ((List.range (2^d)).map (profile d))

variable {d t x y : Nat} {S : Question} {Q : Type} {states : List Q}

theorem profiles_mem (p : Stream.State) :
    p∈profiles d ↔ ∃ x, x<2^d ∧ profile d x=p := by
  simp [profiles,Stream.unique_mem]

theorem profile_eq : profile d x=profile d y ↔ SameColumn d x y := by
  simp [profile,SameColumn]

def profileCover (S : Question) (d t : Nat) :
    Cover (cut (afterSteps S d) d t) (profiles d) :=
  ⟨fun x p => x<2^d ∧ profile d x=p,
   fun q p => q<2^t ∧ S (p.c+3^p.h*q),by
    intro x q
    constructor
    · rintro ⟨u,v,h⟩
      unfold afterSteps at h
      rw [(walk_lift ..).1] at h
      exact ⟨_,(profiles_mem _).mpr ⟨x,u,rfl⟩,⟨u,rfl⟩,v,h⟩
    · rintro ⟨p,_,⟨u,rfl⟩,v,h⟩
      refine ⟨u,v,?_⟩
      rw [afterSteps,(walk_lift ..).1]
      exact h⟩

theorem profiles_bound (a : Between (d+t) S) (l : 5*reserve d≤t)
    (c : Cover (cut S d t) states) : (profiles d).length≤states.length := by
  have pair (p : Stream.State) :
      ∃ z : Nat × Nat, p∈profiles d →
        profile d z.1=p ∧ cut S d t z.1 z.2 ∧
        ∀ y, y<2^d → oddCount d z.1≤oddCount d y → S (y+2^d*z.2) → profile d y=p := by
    by_cases m : p∈profiles d
    · obtain ⟨x,v,rfl⟩ := (profiles_mem _).mp m
      obtain ⟨q,fit,e,h⟩ := high_test a l v
      exact ⟨(x,q),fun _ => ⟨rfl,⟨v,fit,e⟩,fun y b j k => profile_eq.mpr (h y b j k)⟩⟩
    · exact ⟨(0,0),fun v => False.elim (m v)⟩
  let z p := Classical.choose (pair p)
  have spec (p : Stream.State) := Classical.choose_spec (pair p)
  refine c.lower (Stream.unique_nodup _) (fun p => (z p).1) (fun p => (z p).2)
    (fun p m => (spec p m).2.1) ?_
  intro p u q v e f
  rcases Nat.le_total (oddCount d (z p).1) (oddCount d (z q).1) with h|h
  · exact ((spec p u).2.2 _ f.1 h f.2.2).symm.trans (spec q v).1
  exact (spec p u).1.symm.trans ((spec q v).2.2 _ e.1 h e.2.2)

def exactCover (d t : Nat) : Cover (cut (Exact (d+t)) d t) (profiles d) := by
  have e : Exact (d+t)=afterSteps (Exact t) d := by
    funext i
    simp only [afterSteps,Exact,walk,orbit_add]
  rw [e]
  exact profileCover _ _ _

def withinCover (d : Nat) (l : 0<t) : Cover (cut (Within (d+t)) d t) (profiles d) := by
  have e : Within (d+t)=afterSteps (Within t) d :=
    funext fun i => propext (consume d l i)
  rw [e]
  exact profileCover _ _ _

theorem first_sizes :
    (List.range 9).map (fun d => (profiles d).length)=[1,2,4,7,12,21,38,69,127] := by
  decide +kernel

/-!
## Exercise 81.1

**Statement.** Suppose Collatz holds. Read four low bits.
How many distinct rows do we get in the two orders of limits?

<details class="proof" markdown="1">
<summary>Solution</summary>

For each fixed number of high bits, wait until every positive
input in this finite table has reached 1. The all-zero low
prefix rejects the high value zero. Every other low prefix
accepts every high value. So there are two rows, and that
number stays two as we allow more high bits.

If we allow all high parts first, each sufficiently late
deadline gives all 12 columns by `Basin.full_cut` and
`Basin.first_sizes`. The high value that distinguishes
a pair can change when we move the deadline.

</details>
-/

end Collatz.Basin
