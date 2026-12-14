import Collatz.RelativeCost

/-!
# Chapter overview

How small a start can reach a given height by time $n$?
Write $a_n(y)$ for this least start (`Multiplier.LeastBy`).
The question determines which heights we see from any
initial interval by the deadline. It also determines
the running maximum. We cannot use it to specify the
exact column of the table where a given height occurs.

[Chapter 24](Chapter24.html) gave two bounds. The best
multiplier, $P_n(y)/2^n$ (`FirstRows.profile`), gives
an estimate $D_n(y)=\lfloor 2^n y/P_n(y)\rfloor$
(`Multiplier.profileStart`). Every start attaining the
best multiplier lies between $a_n(y)$ and $D_n(y)$.
The width of this interval is at most $\lfloor n/3\rfloor$.

Two things might go wrong with this estimate.

* A path with a worse multiplier might come from a
  smaller start thanks to the additions on its odd steps.
* Even the best path has additions. Ignoring them can
  overestimate the starting value.

We can rule out the first problem for **every** $y\ge 3^n$.
The second problem persists for arbitrarily large targets.
-/

/-!
# How far apart can the starting values move?

A visit in $s$ steps, $h$ of them odd, has the form
$2^s y=3^h v+C$. Add $3^n$ to $y$. To keep the
same steps, add the following **stride** to $v$,
$$
                   L=2^s3^{n-h}.
$$
It is a multiple of $2^s$, so we keep the same input
parities. It is essential here that $h\le s\le n$.
We can also reverse the move on every path to the new
target, by [the inverse word rule](Chapter19.html).

The key observation is that different strides differ
by **more** than the entire possible error in the estimate.
Here is the arithmetic. Put $q=\lfloor n/3\rfloor$ and
compare $2^s3^a$ with $2^t3^b$, where $s+a,t+b\ge n$.

* If $\min(s,t)+\min(a,b)\ge q$, both numbers are
  multiples of a common divisor at least $2^q>q$.
* Otherwise suppose $s\le t$. Then $s+\min(a,b)<q$
  forces $a\ge n-q+b+1$. Since $3^{n-q}\ge 2^n$
  by $9\ge8$, the first product is at least three
  times $2^n3^b$. The second product is at most $2^n3^b$.

This elementary argument avoids a fine estimate on how
closely powers of two can approximate powers of three.
-/

namespace Collatz.Multiplier

variable {n s t a b : Nat}

theorem two_three (n : Nat) : 2^n ≤ 3^(n-n/3) := by
  calc
    _ = (2^3)^(n/3)*2^(n%3) := by rw [← Nat.pow_mul,← Nat.pow_add,Nat.div_add_mod]
    _ ≤ (3^2)^(n/3)*3^(n%3) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← Nat.pow_mul,← Nat.pow_add,show 2*(n/3)+n%3=n-n/3 by omega]

theorem distant_products (u : n≤s+a) (v : t≤n) (h : s+min a b<n/3) :
    2^t*3^b+n/3<2^s*3^a := by
  have d : 3*(2^n*3^b) ≤ 2^s*3^a := by
    calc
      _ ≤ 3*(3^(n-n/3)*3^b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (two_three n))
      _ = 3^(n-n/3+b+1) := by rw [← Nat.pow_add,Nat.pow_succ']
      _ ≤ 3^a := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have f := Nat.mul_le_mul_right (3^b) (Nat.pow_le_pow_right (by decide : 0<2) v)
  have g : n<2^n*3^b :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  omega

theorem stride_gap (s' : s≤n) (t' : t≤n) (u : n≤s+a) (v : n≤t+b)
    (l : 2^s*3^a<2^t*3^b) : 2^s*3^a+n/3<2^t*3^b := by
  by_cases h : min s t+min a b<n/3
  · rcases Nat.le_total s t with p|p
    · rw [Nat.min_eq_left p] at h
      have := distant_products u t' h
      omega
    rw [Nat.min_eq_right p,Nat.min_comm a b] at h
    exact distant_products v s' h
  have q : n/3<2^min s t*3^min a b := by
    calc
      _ < 2^(n/3) := Nat.lt_two_pow_self
      _ ≤ 2^(min s t+min a b) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [Nat.pow_add];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have d : 2^min s t*3^min a b∣2^t*3^b-2^s*3^a := by
    apply Nat.dvd_sub
    · exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.min_le_right ..))
        (Nat.pow_dvd_pow _ (Nat.min_le_right ..))
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.min_le_left ..))
      (Nat.pow_dvd_pow _ (Nat.min_le_left ..))
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) d
  omega

open FirstRows

variable {x y v : Nat}

/-!
# The best multiplier gives the shortest stride

Multiplying the stride by $3^h/2^s$ gives $3^n$.
So the shortest stride (`Multiplier.profileStride`)
is $S=2^n3^n/P_n(y)$. Some path actually realizes
the best multiplier. Its stride is an integer, and
the quotient defining $S$ has no remainder.

The profile repeats after $3^n$ (`FirstRows.profile_period`).
Consequently the estimate $D_n$ increases by exactly $S$.
A maximizing path at $y$ moves up by this same amount.
We will compare this increase with the change in the
**true** least start in the next section.
-/

def stride (n s v : Nat) := 2^s*3^(n-oddCount s v)

theorem stride_score (l : s≤n) (v : Nat) :
    stride n s v * 3^oddCount s v=2^s*3^n := by
  have h := WordGrowth.split_count s v
  rw [stride, Nat.mul_assoc, ← Nat.pow_add,Nat.sub_add_cancel (by omega)]

theorem stride_lift (l : s≤n) (e : walk s v=y) :
    walk s (v+stride n s v)=y+3^n ∧ oddCount s (v+stride n s v)=oddCount s v :=
  rival_lift (by have := WordGrowth.split_count s v;omega) e

theorem stride_down (l : s≤n) (e : walk s v=y+3^n) :
    ∃ u, v=u+stride n s u ∧ walk s u=y ∧ oddCount s u=oddCount s v := by
  obtain ⟨u,f,g,h⟩ := rival_down (by have := WordGrowth.split_count s v;omega) e
  exact ⟨u,by rwa [stride,h],g,h⟩

theorem stride_eq (l : s≤n) (e : walk s v=y) :
    AtProfile n y v s ↔ stride n s v*profile n y=2^n*3^n := by
  have u : 0<stride n s v := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  have m : stride n s v * (2^n*3^oddCount s v)=2^s*(2^n*3^n) := by
    rw [Nat.mul_left_comm,stride_score l,Nat.mul_left_comm (2^n)]
  constructor
  · intro a
    rw [a.2.2,Nat.mul_left_comm] at m
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) m
  intro a
  refine ⟨l,e,?_⟩
  rw [← a, Nat.mul_left_comm (2^s)] at m
  exact Nat.eq_of_mul_eq_mul_left u m

theorem stride_min (l : s≤n) (e : walk s v=y) :
    2^n*3^n ≤ stride n s v*profile n y := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  have u := profile_dom (x:=v) l
  rw [e] at u
  calc
    _ = 2^n*(stride n s v*3^oddCount s v) := by rw [stride_score l];ac_rfl
    _ = stride n s v*(3^oddCount s v*2^n) := by ac_rfl
    _ ≤ stride n s v*(profile n y*2^s) := Nat.mul_le_mul_left _ u
    _ = _ := by ac_rfl

def profileStride (n y : Nat) := 2^n*3^n/profile n y

theorem AtProfile.stride_value (h : AtProfile n y v s) :
    stride n s v=profileStride n y := by
  unfold profileStride
  rw [← (stride_eq h.1 h.2.1).mp h, Nat.mul_div_cancel _ (profile_pos' ..)]

theorem stride_exact (n y : Nat) : profileStride n y*profile n y=2^n*3^n := by
  obtain ⟨v,s,l,e,p⟩ := profile_attained n y
  have a : AtProfile n y v s := ⟨l,e,p⟩
  rw [← a.stride_value]
  exact (stride_eq l e).mp a

theorem stride_le (l : s≤n) (e : walk s v=y) : profileStride n y≤stride n s v :=
  Nat.le_of_mul_le_mul_right (by rw [stride_exact];exact stride_min l e) (profile_pos' ..)

theorem profileStart_step (n y : Nat) :
    profileStart n (y+3^n)=profileStart n y+profileStride n y := by
  rw [profileStart,profile_period,Nat.mul_add,← stride_exact n y,
    Nat.add_mul_div_right _ _ (profile_pos' ..)]
  rfl

theorem AtProfile.step (a : AtProfile n y v s) :
    AtProfile n (y+3^n) (v+profileStride n y) s := by
  obtain ⟨e,q⟩ := stride_lift a.1 a.2.1
  rw [← a.stride_value]
  refine ⟨a.1,e,?_⟩
  rw [q,profile_period, a.2.2]

theorem stride_separation (l : s≤n) (e : walk s v=y) :
    AtProfile n y v s ∨ profileStride n y+n/3<stride n s v := by
  by_cases p : AtProfile n y v s
  · exact Or.inl p
  right
  have z := Nat.lt_of_le_of_ne (stride_le l e) (fun f => p ((stride_eq l e).mpr
    (by rw [← f,stride_exact])))
  obtain ⟨x,t,k,r,b⟩ := profile_attained n y
  have h : AtProfile n y x t := ⟨k,r,b⟩
  rw [← h.stride_value] at z ⊢
  have := WordGrowth.split_count s v
  have := WordGrowth.split_count t x
  exact stride_gap (a:=n-oddCount t x) (b:=n-oddCount s v) k l (by omega) (by omega) z

end Collatz.Multiplier
