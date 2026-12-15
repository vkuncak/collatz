import Collatz.VisitorScan
import Collatz.LaterScore
import Collatz.ErrorWitness

/-!
# Why the comparison matters to the inverse estimate

Return to a fixed target $y$ and deadline $n$.
For each visit with $h$ rises in $s\le n$ steps
use the multiplier $3^h/2^s$. Write

* $a$ for the **least start** of any such visit
  (`Multiplier.leastInput`),
* $p$ for the largest multiplier, and $b$ for the
  least start attaining it (`Multiplier.Preferred`),
* $D=\lfloor y/p\rfloor$ for the inverse estimate
  (`Multiplier.profileStart`).

The error is
$$
           D-a=(D-b)+(b-a).
$$
The first part ignores the additions on a path.
The second part chooses the wrong starting row.
Can we make the second term vanish **for every
target**?

A visit with the best multiplier by a deadline
(`Multiplier.AtProfile`) keeps that advantage if
we move the deadline back to its own date. If
we also won ties at the later deadline, we still
win them at the earlier one.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {x v n s t y N : Nat}

theorem AtProfile.comparison (a : AtProfile n y x s) (l : t≤n) (g : walk t v=y) :
    3^oddCount t v*2^s ≤ 3^oddCount s x*2^t := by
  have h := profile_dom (x:=v) l
  rw [g,Nat.mul_comm (3^_),Nat.mul_comm (profile ..)] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  rw [← Nat.mul_assoc,← Nat.mul_assoc, a.2.2]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  exact Nat.le_of_eq (by ac_rfl)

theorem AtProfile.of_reverse (a : AtProfile n y x s) (l : t≤n) (g : walk t v=y)
    (b : 3^oddCount s x*2^t ≤ 3^oddCount t v*2^s) : AtProfile n y v t := by
  apply at_profile_of_bounds l g
  intro u i j k
  have h := Nat.mul_le_mul_right (2^t) (a.comparison j k)
  have w := Nat.mul_le_mul_right (2^i) b
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos s)
  rw [Nat.mul_right_comm _ (2^t) (2^s)]
  apply Nat.le_trans h
  rw [Nat.mul_right_comm _ (2^i) (2^t)]
  rw [Nat.mul_right_comm (3^oddCount t v)]
  exact w

theorem Preferred.survives (b : Preferred n y x) (a : AtProfile n y x s) :
    ¬Loss x s := by
  rintro ⟨v,t,l,_,u,g|⟨g,f⟩⟩
  · exact Nat.not_le_of_gt g (a.comparison (Nat.le_trans l a.1) (u.trans a.2.1))
  have j := a.of_reverse (Nat.le_trans l a.1) (u.trans a.2.1) (Nat.le_of_eq g)
  exact Nat.not_le_of_gt f (b.2 v t j)

theorem winner_preferred (p : ¬Loss x n) : Preferred n (walk n x) x := by
  have u := winner_profile p
  refine ⟨⟨n,u⟩,?_⟩
  intro v s a
  apply Nat.le_of_not_gt
  intro l
  have g := Nat.le_antisymm (u.comparison a.1 a.2.1) (a.comparison u.1 u.2.1)
  exact p ((loss_iff_deadline ..).mpr ⟨v,s,a.1,a.2.1,Or.inr ⟨g.symm,l⟩⟩)

/-!
# Why returning to the same height is an obstacle

Going around a cycle has multiplier strictly less
than one. Indeed a visit from $y$ to itself in
$t>0$ steps with $h$ rises gives
$3^h(y+1)\le2^t(y+1)$ and the powers cannot tie.
A winning visit cannot arrive at a height already
seen on its own row (`Multiplier.winner_once`).

If $a=b$ for our target and deadline, this makes
winning equivalent to uniqueness by the deadline.
If we win at $n$, our start is $b$, hence $a$.
No smaller start and no earlier visit from $a$
can compete. Conversely, if we are first on our
own table, then $a$ is our row. The visit giving
$b$ on this row has no choice but to arrive at $n$.
-/

theorem cycle_multiplier (p : 0<t) (g : walk t y=y) : 3^oddCount t y<2^t := by
  have u := shifted_lower t y
  rw [g] at u
  have j := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right _ _) u) (Nat.succ_pos _)
  have f : 3^oddCount t y%2=1 := by rw [Nat.pow_mod];simp
  have k : 2^t%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 p)
  omega

theorem winner_once (p : ¬Loss x n) (l : s≤n) (t : walk s x=walk n x) : s=n := by
  apply Nat.le_antisymm l
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have g := cycle_multiplier (t:=j) (by omega) (y:=walk s x)
    ((show walk j (walk s x)=walk (s+j) x from (orbit_add ..).symm).trans t.symm)
  apply p
  apply (loss_iff_deadline ..).mpr
  refine ⟨x,s,l,t,Or.inl ?_⟩
  rw [oddCount_add,Nat.pow_add 3,Nat.pow_add 2,Nat.mul_right_comm (3^oddCount s x),Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos _))
    (Nat.pow_pos (by decide))

theorem preferred_own (p : Preferred n (walk n x) (leastInput n (walk n x))) :
    ¬Loss x n ↔ OwnRow x n := by
  constructor
  · intro w
    have h := (winner_preferred w).unique p
    have v := least_spec n (walk n x)
    rw [← h] at v
    refine ⟨Nat.lt_succ_self _,?_⟩
    intro s l u b t
    have a := v.2 u s l t
    have g : u=x := by omega
    subst u
    exact ⟨winner_once w l t,a⟩
  intro o
  rw [← o.least.unique (least_spec ..)] at p
  obtain ⟨s,t⟩ := p.1
  have g := (o.2 s t.1 x (Nat.lt_succ_self _) t.2.1).1
  subst s
  exact p.survives t

/-!
# A theorem connecting all the earlier deadlines

Now assume winning agrees with first arrival for
every start through time $N$. For $n\le N$,
choose the earliest visit from $a$, at time $t$,
and a maximizing visit from $b$, at time $s$.
The former must win at $t$. The latter wins at
$s$ and so is first in its own table.
If $a<b$, neither order of the times works.

* For $s\le t$, the visit from $a$ matches or beats
  the best multiplier, contradicting minimality of $b$.
* For $t\le s$, the smaller row $a$ arrives in time
  to spoil uniqueness for $b$.

Thus $a=b$. Now [the shift identity](Chapter25.html)
says exactly that adding $3^n$ to the target preserves
the error. This includes the shift from the **first**
period. In the reverse direction use the same identity
and the previous lesson. The equivalence is
`Multiplier.power_period_iff`.
-/

theorem first_least (p : LeastBy n y x) : ∃ t, t≤n ∧ walk t x=y ∧ OwnRow x t := by
  obtain ⟨s,l,g⟩ := p.1
  obtain ⟨t,v,i,a,b⟩ := first_of (Nat.lt_succ_self x) T s
  have h := p.2 v t (Nat.le_trans i l) (b.trans g)
  have z := a.1
  have q : v=x := by omega
  subst v
  exact ⟨t,Nat.le_trans i l,b.trans g,a⟩

theorem same_source (a : LeastBy n y x) (b : Preferred n y v)
    (u : ∀ t≤n, OwnRow x t → ¬Loss x t)
    (w : ∀ t≤n, ¬Loss v t → OwnRow v t) : v=x := by
  obtain ⟨s,h⟩ := b.1
  obtain ⟨t,i,g,l⟩ := first_least a
  have p := a.2 v s h.1 h.2.1
  apply Nat.le_antisymm _ p
  rcases Nat.le_total s t with f|f
  · have k := u t i l
    have j : 3^oddCount s v*2^t≤3^oddCount t x*2^s := Nat.le_of_not_gt
      (fun d => k ((loss_iff_deadline ..).mpr ⟨v,s,f,h.2.1.trans g.symm,Or.inl d⟩))
    exact b.2 x t (h.of_reverse i g j)
  have k := w s h.1 (b.survives h)
  exact (k.2 t f x (Nat.lt_succ_of_le p) (g.trans h.2.1.symm)).2

theorem power_period_iff (N : Nat) :
    (∀ n≤N, ∀ y, excess n (y+3^n)=excess n y) ↔
    (∀ n≤N, ∀ x, ¬Loss x n ↔ OwnRow x n) := by
  constructor
  · intro f n l x
    exact preferred_own ((excess_eq_iff n _).mp (f n l _))
  intro f n l y
  obtain ⟨v,b⟩ := preferred_exists n y
  have j := same_source (least_spec n y) b
    (fun t p => (f t (Nat.le_trans p l) _).mpr) (fun t p => (f t (Nat.le_trans p l) _).mp)
  rw [excess_eq_iff,← j]
  exact b

/-!
# Two small rows suffice

We can apply the time comparison to just the two
starts $a,b$ if we already know they lie in our
checked range. For example, both lie below $M$
as soon as $D<M$.

When the two starts coincide, the inverse error
is precisely the tag of a winning word from the
minimum start to the target (`Multiplier.preferred_error`).
This uses the actual visit time $s\le n$.
A path reaching $y$ at $s$ has
$2^s y=3^h a+C$. Hence $D-a=\lfloor C/3^h\rfloor$.

The last lemma gives another way to enter the
checked range. If our check on $a$ finds a return
within $b_0$ steps, the earliest visit from $a$
must come before this return. The rise bound gives
$D\le a+\lfloor b_0/3\rfloor$.
-/

theorem zero_walk_own (n : Nat) : ¬Loss 0 n ↔ OwnRow 0 n := by
  have z : walk n 0=0 := by
    induction n with
    | zero => rfl
    | succ i ih => exact ih
  apply preferred_own
  rw [z]
  obtain ⟨v,p⟩ := preferred_exists n 0
  obtain ⟨s,t⟩ := p.1
  have a := t.le_start
  have f : profileStart n 0=0 := by simp [profileStart]
  have h := input_bounds n 0
  rwa [show leastInput n 0=v by omega]

theorem equal_if_small (M : Nat)
    (g : ∀ i x, x<M → (¬Loss x i ↔ OwnRow x i))
    (d : profileStart n y<M) : Preferred n y (leastInput n y) := by
  obtain ⟨v,p⟩ := preferred_exists n y
  obtain ⟨s,t⟩ := p.1
  have b := Nat.lt_of_le_of_lt t.le_start d
  have u := Nat.lt_of_le_of_lt (input_bounds n y).1 d
  have w := same_source (least_spec n y) p
    (fun i _ => (g i _ u).mpr) (fun i _ => (g i _ b).mp)
  rwa [← w]

theorem AtProfile.estimate (a : AtProfile n y x s) :
    profileStart n y=2^s*y/3^oddCount s x := by
  rw [profileStart,← Nat.mul_div_mul_left _ _ (Nat.two_pow_pos s),
    ← a.2.2,Nat.mul_left_comm,Nat.mul_div_mul_left _ _ (Nat.two_pow_pos n)]

open ResidueProduct Neighbors

theorem preferred_error (u : Preferred n y (leastInput n y)) :
    ∃ w : Word, w.length≤n ∧ Line w (leastInput n y) y ∧ Live w ∧ excess n y=tag w := by
  obtain ⟨t,a⟩ := u.1
  obtain ⟨w,g,h⟩ := path_word (leastInput n y) t
  subst t
  rw [show orbit T w.length _=y from a.2.1] at h
  have p := (live_iff h).mpr (u.survives a)
  refine ⟨w,a.1,h,p,?_⟩
  rw [excess,a.estimate,path_count h,show 2^w.length*y=_ from h,tag,
    Nat.add_comm (3^_*_),Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.add_sub_cancel]

theorem early_estimate {M b : Nat} (r : checkRow M b (leastInput n y)=true) :
    profileStart n y ≤ leastInput n y + b/3 := by
  let u := leastInput n y
  have a : scanRow M u b 1 (oddCount 1 u) (walk 1 u)=true := by
    simpa only [checkRow,oddCount,Nat.add_zero,walk,orbit,u] using r
  obtain ⟨t,p,l,k,_⟩ := row_ok a
  obtain ⟨i,f,g,h⟩ := first_least (least_spec n y)
  have w : BothMinimum (leastInput n y) i := by
    intro v s z j _ e
    have w := h.2 s j v (Nat.lt_succ_of_le z) e
    exact ⟨Nat.le_antisymm z w.2,w.1⟩
  have j : i<t := Nat.lt_of_not_ge (fun b => Nat.not_le_of_gt ((w.prefix b).higher p) k)
  have := estimate_le f g
  omega

end Collatz.Multiplier
