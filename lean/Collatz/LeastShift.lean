import Collatz.StrideGap

/-!
# Recovering the least start from the inverse tree

We need the actual minimum (`Multiplier.leastInput`),
as well as the estimate. At deadline zero we can only
start at $y$. At the next deadline take the smallest
of $y$ and the old minima at its parents. The even
parent $2y$ always exists. The odd parent
$2\lfloor y/3\rfloor+1$ (`FirstRows.prior`)
exists only for $y\equiv2\pmod3$.

This recursion agrees with the table of visits
(`FirstRows.seen`). The target occurs by the deadline
in the table of $N$ rows just when the minimum
is below $N$. We write $E_n(y)=D_n(y)-a_n(y)$
(`Multiplier.excess`) for the error.
-/

namespace Collatz.Multiplier

open FirstRows BandRecord

variable {n v s y x i u N : Nat}

def leastInput : Nat → Nat → Nat
  | 0,y => y
  | n+1,y => min y (min (leastInput n (2*y))
      (if y%3=2 then leastInput n (prior y) else y))

theorem least_seen (n y N : Nat) :
    leastInput n y<N ↔ y ∈ seen T N n := by
  induction n generalizing y with
  | zero =>
    rw [leastInput,all_seen]
    refine ⟨fun l => ⟨y,0,l,Nat.le_refl _,rfl⟩,?_⟩
    rintro ⟨x,i,l,b,e⟩
    have : i=0 := by omega
    subst i
    exact e ▸ l
  | succ n ih =>
    rw [leastInput,seen_succ,← ih,← ih]
    split <;> omega

theorem least_spec (n y : Nat) : LeastBy n y (leastInput n y) := by
  obtain ⟨x,h⟩ := least_by_exists n y
  have u : leastInput n y≤x := by
    obtain ⟨i,l,e⟩ := h.1
    exact Nat.le_of_lt_succ ((least_seen ..).mpr (all_seen.mpr
      ⟨x,i,Nat.lt_succ_self _,l,e⟩))
  obtain ⟨v,s,l,b,e⟩ := all_seen.mp ((least_seen ..).mp (Nat.lt_succ_self (leastInput n y)))
  have := h.2 v s b e
  rwa [show leastInput n y=x by omega]

theorem input_le (l : s≤n) (e : walk s v=y) : leastInput n y≤v :=
  (least_spec n y).2 _ _ l e

theorem estimate_le (l : s≤n) (e : walk s v=y) : profileStart n y≤v+s/3 := by
  subst y
  exact Nat.le_of_lt_succ (predicted_start.mp (predicted_later
    (predicted_prefix (Nat.lt_succ_self _) (Nat.le_refl _)) l))

def excess (n y : Nat) := profileStart n y-leastInput n y

theorem input_bounds (n y : Nat) :
    leastInput n y≤profileStart n y ∧ profileStart n y≤leastInput n y+n/3 := by
  obtain ⟨v,s,l,e,p⟩ := profile_attained n y
  have a : AtProfile n y v s := ⟨l,e,p⟩
  obtain ⟨i,b,f⟩ := (least_spec n y).1
  exact ⟨Nat.le_trans (input_le l e) a.le_start,Nat.le_trans (estimate_le b f) (by omega)⟩

/-!
# Why one shift suffices

Among the maximizing paths take one with smallest
source $b$ (`Multiplier.Preferred`). Shift the target
from $y$ to $y+3^n$. This source becomes $b+S$.
Consider any rival at the **new** target. Move it back
to recover a start $v$ with stride $L$.

* If it too maximizes the multiplier, then $v\ge b$
  and $L=S$.
* Otherwise $b\le D_n(y)\le v+\lfloor n/3\rfloor$
  and $L>S+\lfloor n/3\rfloor$. Therefore $v+L>b+S$.

In fact the proof in Lean constructs $b$ by moving
a least source back. Every path from the new minimum
attains the best multiplier (`Multiplier.one_shift`).
This includes deadline zero. The result gives a
sufficient threshold and makes no claim of sharpness.
-/

def Preferred (n y v : Nat) :=
  (∃ s, AtProfile n y v s) ∧ ∀ x i, AtProfile n y x i → v≤x

theorem Preferred.unique (a : Preferred n y v) (b : Preferred n y u) : v=u := by
  obtain ⟨s,p⟩ := a.1
  obtain ⟨i,q⟩ := b.1
  exact Nat.le_antisymm (a.2 u i q) (b.2 v s p)

theorem shifted_origin (h : LeastBy n (y+3^n) x) (l : s≤n) (e : walk s x=y+3^n) :
    ∃ v, Preferred n y v ∧ AtProfile n y v s ∧ x=v+profileStride n y := by
  obtain ⟨v,f,g,_⟩ := stride_down l e
  rcases stride_separation l g with a|d
  · rw [a.stride_value] at f
    refine ⟨v,⟨⟨s,a⟩,?_⟩,a,f⟩
    intro u i p
    have := h.2 _ _ p.1 p.step.2.1
    omega
  obtain ⟨u,i,k,r,b⟩ := profile_attained n y
  have p : AtProfile n y u i := ⟨k,r,b⟩
  have := h.2 _ _ k p.step.2.1
  have := p.le_start
  have := estimate_le l g
  omega

theorem preferred_exists (n y : Nat) : ∃ v, Preferred n y v := by
  have h := least_spec n (y+3^n)
  obtain ⟨s,l,e⟩ := h.1
  obtain ⟨v,p,_⟩ := shifted_origin h l e
  exact ⟨v,p⟩

theorem Preferred.step (p : Preferred n y v) :
    leastInput n (y+3^n)=v+profileStride n y := by
  have h := least_spec n (y+3^n)
  obtain ⟨s,l,e⟩ := h.1
  obtain ⟨u,q,_,b⟩ := shifted_origin h l e
  rw [b,p.unique q]

theorem one_shift (b : 3^n≤y) (h : LeastBy n y x) (l : s≤n) (e : walk s x=y) :
    AtProfile n y x s := by
  obtain ⟨z,f⟩ := Nat.exists_eq_add_of_le' b
  rw [f] at h e ⊢
  obtain ⟨v,_,a,rfl⟩ := shifted_origin h l e
  exact a.step

theorem one_shift_preferred (b : 3^n≤y) : Preferred n y (leastInput n y) := by
  have h := least_spec n y
  obtain ⟨s,l,e⟩ := h.1
  exact ⟨⟨s,one_shift b h l e⟩,fun v i a => input_le a.1 a.2.1⟩

/-!
# Where to look for the largest error

The estimate moves by $S$ and the actual minimum moves
by $S+b-a_n(y)$. Subtract to see that
$$
         E_n(y)-E_n(y+3^n)=b-a_n(y).
$$
So a strict decrease would detect a genuine disagreement
between our two choices of starting value. Once the
first shift has taken place, the right side is zero.

To bound the error for **all** targets at a fixed
deadline, it suffices to check $0\le y<3^n$.
This is still an exponential search.

[Chapter 33](Chapter33.html) excludes a strict decrease
for every target through time 1,024 using one native
check. Its [general criterion](results.html#r-binary-ternary)
connects this question about targets with periodicity
in the starting number.

**Open question** Does a strict decrease ever occur?
The [example with error five](results.html#r-last-four)
only shows an error in the numerical estimate. Its
least start actually attains the best multiplier.
-/

theorem Preferred.excess_step (p : Preferred n y v) :
    excess n (y+3^n)=profileStart n y-v := by
  rw [excess,profileStart_step,p.step]
  omega

theorem excess_decreases (n y : Nat) : excess n (y+3^n)≤excess n y := by
  obtain ⟨v,p⟩ := preferred_exists n y
  obtain ⟨s,a⟩ := p.1
  have := input_le a.1 a.2.1
  rw [p.excess_step,excess]
  omega

theorem excess_stable (b : 3^n≤y) : excess n (y+3^n)=excess n y :=
  (one_shift_preferred b).excess_step

theorem excess_eq_iff (n y : Nat) :
    excess n (y+3^n)=excess n y ↔ Preferred n y (leastInput n y) := by
  refine ⟨fun e => ?_,fun p => p.excess_step⟩
  obtain ⟨v,p⟩ := preferred_exists n y
  obtain ⟨s,a⟩ := p.1
  have := a.le_start
  have := input_le a.1 a.2.1
  rw [p.excess_step,excess] at e
  rwa [show leastInput n y=v by omega]

theorem excess_mod (n y : Nat) : excess n y≤excess n (y%3^n) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases u : y<3^n
    · rw [Nat.mod_eq_of_lt u];exact Nat.le_refl _
    obtain ⟨z,h⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt u)
    have p : 0<3^n := Nat.pow_pos (by decide)
    have := ih z (by omega)
    rw [h,Nat.add_mod_right]
    exact Nat.le_trans (excess_decreases n z) this

theorem excess_bound (n d : Nat) : (∀ y, excess n y≤d) ↔ (∀ y<3^n, excess n y≤d) :=
  ⟨fun h y _ => h y,fun h y => Nat.le_trans (excess_mod n y) (h _ (Nat.mod_lt _ (Nat.pow_pos (by decide))))⟩

theorem profileStride_step (n y : Nat) : profileStride n (y+3^n)=profileStride n y := by
  rw [profileStride,profile_period];rfl

theorem Preferred.next (p : Preferred n y v) :
    Preferred n (y+3^n) (v+profileStride n y) := by
  rw [← p.step]
  exact one_shift_preferred (by omega)

theorem Preferred.progression (p : Preferred n y v) (r : Nat) :
    leastInput n (y+3^n*(r+1))=v+profileStride n y*(r+1) ∧
    excess n (y+3^n*(r+1))=profileStart n y-v := by
  induction r generalizing v y with
  | zero => simpa only [Nat.zero_add,Nat.mul_one] using And.intro p.step p.excess_step
  | succ r ih =>
    have a := ih p.next
    rw [profileStride_step,profileStart_step] at a
    rw [Nat.mul_succ (3^n),Nat.mul_succ (profileStride n y)]
    rw [show y+ (3^n*(r+1)+3^n)=y+3^n+3^n*(r+1) by omega]
    omega

/-!
## Exercise 25.1

**Statement.** At deadline two, find the least starting
number which reaches $2+9r$ by the deadline for any $r\ge0$.
Does it use all the available time?

<details class="proof" markdown="1">
<summary>Solution</summary>

The target $2$ has parents $4$ and $1$. Neither
parent has an odd parent. The largest multiplier
is $3/2$ from the one-step path starting at $1$.
The shortest stride is $9/(3/2)=6$. Therefore
the least start is $1+6r$ by `Multiplier.Preferred.progression`
for $r>0$ and directly at zero. One step always
suffices. The estimate agrees because
$\lfloor 2/(3/2)\rfloor=1$.

</details>
-/

end Collatz.Multiplier
