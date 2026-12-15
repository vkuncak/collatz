import Collatz.SmallRivals

/-!
# Estimating the least starting number

Reverse the question. Fix a target $y$ and a deadline $n$.
Which is the smallest start that reaches $y$ by then?
Write $a$ for that start (`Multiplier.LeastBy`). It exists
because we allow a path of length zero from $y$. It need
not get there first.

Let $P=P_n(y)$ be the profile. The inverse estimate for
the least start is the integer
$$
                D=\lfloor 2^n y/P\rfloor .
$$
Indeed the [prediction for $N$ starts](results.html#r-last-rows)
includes $y$ precisely when $D<N$. Every maximizing start
$v$ lies between $a$ and $D$. How wide can the gap be?

In [the high path estimate](results.html#r-arc-charge)
we rounded the error to one tenth. Go back to the proof.
With distinct inputs at least $32^m$, the additions in
the shortcut map account for at most the following fraction
of the final height, after clearing denominators,
$$
 \frac{B}{A}=\frac{3712\cdot29^m}{3\cdot32^m}.
$$
We use `BandRecord.total_charge` with $A$ (`Multiplier.arcScale`)
and $B$ (`Multiplier.arcError`). The first arrival from
$[0,X]$ has sufficiently large inputs as soon as $2X\ge A$.
For any start at most $X$ reaching $y$ by $n$ this gives
$(A-B)2^n y\le A P X$.
-/

namespace Collatz.Multiplier

open FirstRows BandRecord

variable {m x n v s i y z N q : Nat}

def arcScale (m : Nat) := 3*32^m

def arcError (m : Nat) := 3712*29^m

theorem arcScale_pos (m : Nat) : 0<arcScale m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem arcScale_cut (b : arcScale m≤2*x) : ∀ u, u<32^m → T u<x+1 := by
  intro u l
  unfold arcScale at b
  unfold T
  split <;> omega

theorem first_correction (b : arcScale m≤2*x) (h : First T (x+1) i z) :
    arcScale m*(2^i*walk i z)≤
       arcScale m*(3^oddCount i z*z)+arcError m*(2^i*walk i z) := by
  have e := total_charge (high_first h (arcScale_cut b))
    (fun a c l u => simple_first h a c l (by omega))
  have d := charges i z
  rw [← d]
  rw [← d] at e
  unfold arcScale arcError
  rw [Nat.mul_add, Nat.mul_assoc 3 (32^m) _, Nat.mul_assoc 3 (32^m) _,
    Nat.mul_assoc 3712 (29^m) _]
  exact Nat.add_le_add_left e _

theorem relative_cost {X : Nat} (b : arcScale m≤2*X) (d : x≤X) (l : i≤n) :
    arcScale m*(2^n*walk i x)≤
      arcScale m*(profile n (walk i x)*X)+arcError m*(2^n*walk i x) := by
  obtain ⟨j,z,a,h,e⟩ := first_of (Nat.lt_succ_of_le d) T i
  change walk j z=walk i x at e
  rw [← e]
  have w := first_correction b h
  have r := Nat.le_trans a l
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  calc
    _ = 2^n*(arcScale m*(2^j*walk j z)) := by ac_rfl
    _ ≤ 2^n*(arcScale m*(3^oddCount j z*z)+arcError m*(2^j*walk j z)) :=
      Nat.mul_le_mul_left _ w
    _ = arcScale m*(3^oddCount j z*2^n*z)+2^j*(arcError m*(2^n*walk j z)) := by
      rw [Nat.mul_add];ac_rfl
    _ ≤ arcScale m*(profile n (walk j z)*2^j*X)+2^j*(arcError m*(2^n*walk j z)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul (profile_dom r)
        (Nat.le_of_lt_succ h.1))) (Nat.le_refl _)
    _ = _ := by rw [Nat.mul_add (2^j) (arcScale m*_)]; ac_rfl

/-!
## Multiplicative accuracy without a time restriction

Take $X=a$. The inverse estimate (`Multiplier.profileStart`)
and **every** maximizing start $v$ satisfy
$$
      a\le v\le D,\qquad (A-B)D\le A a
$$
when $2a\ge A$. Fix a precision $q\ge1$ and take $m$
so large that $(q+1)B<A$. Once $a$ is large enough we
get $q(D-a)\le a$. This is uniform in the target and
deadline. The estimate may still be off by one or more,
which matters when we take the smallest possible table.
-/

def profileStart (n y : Nat) := 2^n*y/profile n y

def LeastBy (n y x : Nat) := (∃ i, i≤n ∧ walk i x=y) ∧
  ∀ v s, s≤n → walk s v=y → x≤v

theorem least_by_exists (n y : Nat) : ∃ x, LeastBy n y x := by
  suffices ∀ x, (∃ i, i≤n ∧ walk i x=y) → ∃ v, LeastBy n y v from
    this y ⟨0,Nat.zero_le _,rfl⟩
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro h
    by_cases q : ∃ v, v<x ∧ ∃ s, s≤n ∧ walk s v=y
    · obtain ⟨v,l,b⟩ := q
      exact ih v l b
    exact ⟨x,h,fun v s l e => Nat.le_of_not_gt (fun b => q ⟨v,b,s,l,e⟩)⟩

theorem LeastBy.unique {u : Nat} (a : LeastBy n y x) (b : LeastBy n y u) : x=u := by
  obtain ⟨i,l,e⟩ := a.1
  obtain ⟨s,t,f⟩ := b.1
  exact Nat.le_antisymm (a.2 u s t f) (b.2 x i l e)

theorem profile_pos' (n y : Nat) : 0<profile n y :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos n) (profile_bounds n y).1

theorem AtProfile.le_start (a : AtProfile n y v s) : v≤profileStart n y := by
  apply (Nat.le_div_iff_mul_le (profile_pos' n y)).mpr
  rw [Nat.mul_comm]
  exact a.source

theorem estimate_start (n y : Nat) : profile n y*profileStart n y ≤ 2^n*y :=
  Nat.mul_div_le _ _

theorem predicted_start : Predicted N n y ↔ profileStart n y<N := by
  exact (Nat.div_lt_iff_lt_mul (profile_pos' n y)).symm

theorem start_close {X : Nat} (b : arcScale m≤2*X) (d : x≤X) (l : i≤n) (e : walk i x=y) :
    (arcScale m-arcError m)*profileStart n y ≤ arcScale m*X := by
  have h := relative_cost b d l
  rw [e] at h
  apply Nat.le_of_mul_le_mul_left _ (profile_pos' n y)
  rw [Nat.mul_left_comm, Nat.mul_left_comm (profile n y) (arcScale m)]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (estimate_start n y)) ?_
  rw [Nat.sub_mul]
  omega

theorem LeastBy.sandwich (u : LeastBy n y x) (b : arcScale m≤2*x)
    (a : AtProfile n y v s) :
    x≤v ∧ v≤profileStart n y ∧
    (arcScale m-arcError m)*profileStart n y ≤ arcScale m*x := by
  obtain ⟨i,l,e⟩ := u.1
  exact ⟨u.2 v s a.1 a.2.1,a.le_start,start_close b (Nat.le_refl _) l e⟩

theorem arcError_small (q : Nat) : ∃ m, q*arcError m < arcScale m := by
  let t := q*3712
  refine ⟨10*t,?_⟩
  unfold arcError arcScale
  rw [← Nat.mul_assoc,Nat.pow_mul 29 10 t,Nat.pow_mul 32 10 t]
  calc
    _ < 2^t*(29^10)^t := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_two_pow_self (n:=t)) (Nat.pow_pos (Nat.pow_pos (by decide)))
    _ = (2*29^10)^t := (Nat.mul_pow ..).symm
    _ ≤ (32^10)^t := Nat.pow_le_pow_left (by decide +kernel) t
    _ ≤ 3*(32^10)^t := Nat.le_mul_of_pos_left _ (by decide : 0<3)

theorem relative_approx (q : Nat) :
    ∃ L, ∀ {n y x}, L≤x → LeastBy n y x →
      x≤profileStart n y ∧ q*(profileStart n y-x)≤x := by
  obtain ⟨m,h⟩ := arcError_small (q+1)
  refine ⟨arcScale m,?_⟩
  intro n y x l u
  obtain ⟨v,s,a⟩ := profile_attained n y
  obtain ⟨d,f,r⟩ := u.sandwich (m:=m) (by omega) (show AtProfile n y v s from a)
  have p := Nat.le_trans d f
  refine ⟨p,?_⟩
  rw [Nat.mul_sub]
  have e := Nat.le_of_lt h
  rw [Nat.succ_mul] at e
  have z : q*arcScale m ≤ (q+1)*(arcScale m-arcError m) := by
    rw [Nat.mul_sub,Nat.succ_mul,Nat.succ_mul]
    omega
  have k : arcScale m*(q*profileStart n y) ≤ arcScale m*((q+1)*x) := by
    rw [← Nat.mul_assoc,Nat.mul_comm (arcScale m),Nat.mul_left_comm (arcScale m)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ z) (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ r)
  have a := Nat.le_of_mul_le_mul_left k (arcScale_pos _)
  rw [Nat.succ_mul] at a
  omega

/-!
## All misses in one interval

Now fix the table size $N>A$ with $2B<A$. Suppose an
actual visit from $x<N$ has been missed by the deadline.
Then $D\ge N$. Apply the same argument using
$X=\max(x,\lfloor N/2\rfloor)$. It gives
$(A-B)N\le AX$. Since $A-B>A/2$, the maximum must be
$x$. Thus every such source lies in the last
$\lfloor BN/A\rfloor$ rows.

Unlike the [earlier bound](results.html#r-last-rows)
of $\lfloor n/3\rfloor$ rows, this interval is fixed
once we choose $N$ and $m$. We can use the smaller
of the two bounds. For any fraction $1/q$, all sufficiently
large tables confine every miss at every deadline to
their last $\lfloor N/q\rfloor$ rows.
-/

theorem missed_row (p : 2*arcError m<arcScale m) (b : arcScale m<N)
    (l : i≤n) (e : walk i x=y) (h : ¬Predicted N n y) :
    arcScale m*(N-x)≤arcError m*N := by
  have z := start_close (X:=max x (N/2)) (m:=m) (by omega) (Nat.le_max_left ..) l e
  have r := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_gt
    (show ¬profileStart n y<N by rw [← predicted_start];exact h))) z
  rw [Nat.sub_mul] at r
  rw [Nat.mul_sub]
  rcases Nat.le_total (N/2) x with a|a
  · rw [Nat.max_eq_left a] at r
    omega
  rw [Nat.max_eq_right a] at r
  have d : 2*(arcScale m*(N/2)) ≤ arcScale m*N := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have g := Nat.mul_lt_mul_of_pos_right p (show 0<N by omega)
  rw [Nat.mul_assoc] at g
  omega

theorem uniform_strip (q : Nat) : ∃ L, ∀ {N n y x i}, L≤N → i≤n →
    walk i x=y → ¬Predicted N n y → q*(N-x)≤N := by
  obtain ⟨m,p⟩ := arcError_small (q+2)
  refine ⟨arcScale m+1,?_⟩
  intro N n y x i a l e h
  have b := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2≤q+2)) p
  have v := missed_row b a l e h
  apply Nat.le_of_mul_le_mul_left _ (arcScale_pos m)
  calc
    _ = q*(arcScale m*(N-x)) := by ac_rfl
    _ ≤ q*(arcError m*N) := Nat.mul_le_mul_left _ v
    _ = q*arcError m*N := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans
      (Nat.mul_le_mul_right _ (by omega : q≤q+2)) (Nat.le_of_lt p))

end Collatz.Multiplier
