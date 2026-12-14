import Collatz.LeastShift
import Collatz.ProfileCheck

/-!
# Five missed table sizes, infinitely often

Suppose the first $N$ starts reach $y$ by step $n$
but the inverse test says they do not (`Multiplier.Miss`).
This is precisely the interval
$$
                       a_n(y)<N\le D_n(y).
$$
Its length in integers is the error. Once $y\ge 3^n$
the entire interval translates by $S$ when we add $3^n$
to the target.

We can start even earlier if the minimum already
achieves the profile. Take the [46-bit example](results.html#r-last-four)
with deadline $57$ and $38$ odd steps. Its stride is
$L=2^{57}3^{19}$. For each integer $r\ge0$ put
$$
   N_r=2^{46}+r L,\qquad y_r=659595565270016+r3^{57}.
$$
The least start is $N_r-5$, while the estimate is $N_r$.
The inverse test misses $y_r$ exactly for table sizes
$N_r-4,\ldots,N_r$. The error is constant and its ratio
to the starting number tends to zero, as
[Chapter 24](Chapter24.html) predicts.

We are varying the **table size**. For $r>0$ these
are examples for general initial intervals. They do
not give infinitely many new bit lengths for the
special case of tables with a power of two rows.
-/

namespace Collatz.Multiplier

open FirstRows

variable {n y N x s : Nat}

def Miss (n y N : Nat) := y ∈ seen T N n ∧ ¬Predicted N n y

theorem miss_iff (n y N : Nat) :
    Miss n y N ↔ leastInput n y<N ∧ N≤profileStart n y := by
  rw [Miss,← least_seen,predicted_start,Nat.not_lt]

theorem miss_period (b : 3^n≤y) :
    Miss n (y+3^n) (N+profileStride n y) ↔ Miss n y N := by
  rw [miss_iff,miss_iff,profileStart_step,(one_shift_preferred b).step]
  omega

theorem preferred_of_least (h : LeastBy n y x) (a : AtProfile n y x s) :
    Preferred n y x := ⟨⟨s,a⟩,fun _ _ b => h.2 _ _ b.1 b.2.1⟩

theorem preferred46 : Preferred 57 target46 source46 := by
  apply preferred_of_least (s:=57) least46.1
  exact ⟨Nat.le_refl _,check46.1,by rw [check46.2,profile46]⟩

theorem stride46 : profileStride 57 target46=2^57*3^19 := by
  rw [profileStride,profile46]

theorem repeat46 (r : Nat) :
    leastInput 57 (target46+3^57*r)=source46+2^57*3^19*r ∧
    excess 57 (target46+3^57*r)=5 := by
  cases r with
  | zero =>
    have a := (least_spec ..).unique least46.1
    simp only [Nat.mul_zero,Nat.add_zero]
    refine ⟨a,?_⟩
    rw [excess,a,least46.2.2,Nat.add_sub_cancel_left]
  | succ r =>
    have a := preferred46.progression r
    rw [stride46,least46.2.2] at a
    omega

theorem misses46 (r N : Nat) :
    Miss 57 (target46+3^57*r) N ↔
      source46+2^57*3^19*r<N ∧ N≤2^46+2^57*3^19*r := by
  have a := repeat46 r
  rw [miss_iff]
  unfold excess source46 at *
  omega

/-!
## How do we know when the visit occurs?

Every path reaching $y+3^n r$ in $s\le n$ steps from
below $N+Sr$ comes from a path of the same length
to $y$ starting below $N$. Going back one period
subtracts at least $S$ and preserves the parity word.

At $y_0$ there was just one visit from below $2^{46}$
by the deadline. So the only possible visit at $y_r$
from below $N_r$ is the translation of that visit.
The formula for the minimum guarantees its existence.
Thus we know its actual first date, step 57. There
is no claim that it is the maximum at that step.
-/

theorem early_down (n y N r : Nat) (l : s≤n) (e : walk s x=y+3^n*r)
    (b : x<N+profileStride n y*r) :
    ∃ v, v<N ∧ walk s v=y ∧ x=v+stride n s v*r ∧ oddCount s v=oddCount s x := by
  induction r generalizing x y N with
  | zero => exact ⟨x,by simpa using b,by simpa using e,by simp,rfl⟩
  | succ r ih =>
    rw [Nat.mul_succ,show y+(3^n*r+3^n)=y+3^n+3^n*r by omega] at e
    rw [Nat.mul_succ] at b
    obtain ⟨u,c,d,f,g⟩ := ih (y+3^n) (N+profileStride n y) e (by rw [profileStride_step];omega)
    obtain ⟨v,j,k,p⟩ := stride_down l d
    have := stride_le l k
    refine ⟨v,by omega,k,?_,p.trans g⟩
    rw [f,show stride n s u=stride n s v by rw [stride,stride,p],j,Nat.mul_succ]
    omega

theorem only46_step (r : Nat)
    (b : x<2^46+2^57*3^19*r) (l : s≤57) (e : walk s x=target46+3^57*r) :
    x=source46+2^57*3^19*r ∧ s=57 := by
  obtain ⟨v,u,f,z,p⟩ := early_down 57 target46 (2^46) r l e (by rwa [stride46])
  obtain ⟨rfl,rfl⟩ := only46 u l f
  rw [stride,check46.2] at z
  exact ⟨z,rfl⟩

theorem first46_step (r : Nat) :
    First T (2^46+2^57*3^19*r) 57 (source46+2^57*3^19*r) ∧
    walk 57 (source46+2^57*3^19*r)=target46+3^57*r := by
  have d : source46<2^46 := by decide
  obtain ⟨s,l,e⟩ := (least_spec 57 (target46+3^57*r)).1
  rw [(repeat46 r).1] at e
  have j := (only46_step r (by omega) l e).2
  subst s
  refine ⟨⟨by omega,?_⟩,e⟩
  intro i a v g f
  have h := only46_step r g a (f.trans e)
  exact ⟨h.2,Nat.le_of_eq h.1.symm⟩

/-!
## The same phenomenon among the small starts

Return to 27 from [Chapter 23](Chapter23.html). Follow
five steps rather than eight,
$$
       27\to41\to62\to31\to47\to71.
$$
At this deadline 27 is the minimum for 71. The profile
is 81, so the estimate is $\lfloor32\cdot71/81\rfloor=28$.
The error is one. It is as large as possible since
$\lfloor 5/3\rfloor=1$. The stride is 96.
-/

theorem error71 :
    walk 5 27=71 ∧ leastInput 5 71=27 ∧ profile 5 71=81 ∧
    profileStride 5 71=96 ∧ profileStart 5 71=28 ∧ excess 5 71=1 := by
  decide +kernel

theorem worst_five (y : Nat) : excess 5 y≤excess 5 71 := by
  have a := (input_bounds 5 y).2
  rw [error71.2.2.2.2.2,excess]
  omega

end Collatz.Multiplier
