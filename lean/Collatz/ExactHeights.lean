import Collatz.RoundingRoom

/-!
# How high can an exact visit go?

Let $2^k$ be a bound on the starts, which are taken
strictly below it. The longest possible initial climb
uses $k$ rises. Indeed $i$ initial rises require
$2^i\mid a+1$ by [the all-rise test](Chapter03.html).
By `Multiplier.ShortShape` an exact visit therefore has
at most $k+1$ rises. To use the extra one requires
at least one fall.

Consequently an exact visit satisfies $y<3^k$ even
with no time limit. To check this, take the inequality
$2^s y<3^h(a+1)$. For $h\le k$ use $s\ge h$ and
$2^{k-h}\le3^{k-h}$. For $h=k+1$ use $s\ge k+2$.
The extra rise and one fall give a net factor $3/4$.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {x a y n s k h : Nat}

theorem initial_bits (p : a<2^k) (u : oddCount n a=n) : n≤k := by
  have w := (no_falls n a).mp (by unfold falls;omega)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans (Nat.le_of_dvd (Nat.succ_pos a) w) p)

theorem ShortShape.rises (f : ShortShape a s) (p : a<2^k) :
    oddCount s a≤k+1 := by
  obtain ⟨i,_,u,t,_⟩ := f
  exact Nat.le_trans t (Nat.succ_le_succ (initial_bits p u))

theorem half_scale (l : h≤s) (p : h≤k) : 3^h*2^k ≤ 2^s*3^k := by
  calc
    _ = 2^h*(3^h*2^(k-h)) := by
      rw [Nat.mul_left_comm (2^h),← Nat.pow_add,Nat.add_sub_of_le p]
    _ ≤ 2^s*(3^h*3^(k-h)) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by rw [← Nat.pow_add,Nat.add_sub_of_le p]

theorem ExactVisit.height (e : ExactVisit a s) (p : a<2^k) : walk s a<3^k := by
  have t := ((exact_shape ..).mp e).rises p
  have c := split_count s a
  apply Nat.lt_of_mul_lt_mul_left (a:=2^s)
  apply Nat.lt_of_lt_of_le ((exact_iff ..).mp e)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (show a+1≤2^k from p))
  by_cases b : oddCount s a≤k
  · exact half_scale (by omega) b
  have l : k+2≤s := by
    have := initial_bits (n:=s) p
    omega
  rw [show oddCount s a=k+1 by omega,Nat.pow_succ]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))
  rw [Nat.pow_add]
  calc
    _ ≤ 3^k*2^2*2^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
    _ = _ := by ac_rfl

theorem zero_height (u : leastInput n y<2^k) (h : excess n y=0) : y<3^k := by
  obtain ⟨s,_,e,q⟩ := (zero_iff_exact (least_spec n y)).mp h
  exact e ▸ q.height u

theorem high_error (p : x<2^k) (l : s≤n) (e : walk s x=y) (hi : 3^k≤y) :
    0<excess n y := by
  apply Nat.pos_of_ne_zero
  intro z
  exact Nat.not_lt_of_ge hi (zero_height (Nat.lt_of_le_of_lt (input_le l e) p) z)

/-!
# When is the bound attained?

At time $k$, the row $2^k-1$ attains $3^k-1$. This
is [the sharp growth example](Chapter01.html). Its
visit is exact. To see it is the least row, take
any visit by $k$ and use the shifted growth bound
$2^s(y+1)\le3^s(a+1)$. Substituting $y+1=3^k$
forces $a+1\ge2^k$.

Thus $3^k-1$ is exactly the largest height for which
the inverse search can ever have zero error with a
source below $2^k$ (`Multiplier.sharp_zero`).
Beyond that height there is at least one whole row
of error **at every deadline reaching that high from
the table**. The error is relative to the least row.
It need not move the prediction out of the table.
-/

theorem sharp_zero (k : Nat) :
    walk k (2^k-1)=3^k-1 ∧ leastInput k (3^k-1)=2^k-1 ∧ excess k (3^k-1)=0 := by
  have p := Nat.two_pow_pos k
  have h : 2^k-1+1=2^k*1 := by omega
  have r : walk k (2^k-1)=3^k-1 := by
    have := odd_run_shift h
    omega
  have w : LeastBy k (3^k-1) (2^k-1) := by
    refine ⟨⟨k,Nat.le_refl _,r⟩,fun a i l e => ?_⟩
    have t := PeakTail.envelope a i
    rw [e,Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<3))] at t
    have u := Nat.le_of_mul_le_mul_left
      (Nat.le_trans (half_scale (Nat.le_refl i) l) t) (Nat.pow_pos (by decide))
    omega
  have c : oddCount k (2^k-1)=k := Coordinated.initial_count h
  exact ⟨r,(least_spec ..).unique w,(zero_iff_exact w).mpr
    ⟨k,Nat.le_refl _,r,after_run c (Nat.le_refl _) (by omega)⟩⟩

/-!
# A short witness regardless of the deadline

A height $y>0$ can always be visited from $y$ at
time zero. Thus $1\le a\le y$ for the least source.
The exact inequality gives
$$
       2^s a < 3^h(a+1) \le 2^{2h+1} a .
$$
In particular $s\le2h\le2k+2$. Even if we inspect a
visit billions of steps later, the height must already
occur on this short initial segment of the **least**
row when the estimate is right (`Multiplier.zero_short`).
-/

theorem least_positive (n : Nat) (p : 0<y) : 0<leastInput n y := by
  obtain ⟨s,_,e⟩ := (least_spec n y).1
  apply Nat.pos_of_ne_zero
  intro h
  have t : ∀ j, walk j 0=0 := by
    intro j
    induction j with
    | zero => rfl
    | succ i ih => exact ih
  rw [h,t] at e
  omega

theorem ExactVisit.duration (u : ExactVisit a s) (p : 0<a) (h : a≤walk s a) :
    s≤2*oddCount s a := by
  have w : 2^s*a < 2^(2*oddCount s a+1)*a := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
    apply Nat.lt_of_lt_of_le ((exact_iff ..).mp u)
    rw [Nat.pow_succ, Nat.pow_mul,Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by omega)
  have l := Nat.lt_of_mul_lt_mul_right w
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp l)

theorem zero_short (p : 0<y) (l : leastInput n y<2^k) (e : excess n y=0) :
    ∃ s, s≤n ∧ s≤2*k+2 ∧ walk s (leastInput n y)=y ∧ ExactVisit (leastInput n y) s := by
  obtain ⟨s,b,w,a⟩ := (zero_iff_exact (least_spec n y)).mp e
  have h : leastInput n y≤y := input_le (Nat.zero_le n) (show walk 0 y=y from rfl)
  have j := a.duration (least_positive _ p) (by rw [w];exact h)
  have := ((exact_shape ..).mp a).rises l
  exact ⟨s,b,by omega,w,a⟩

end Collatz.Multiplier
