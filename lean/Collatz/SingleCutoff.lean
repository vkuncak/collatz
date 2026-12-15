import Collatz.LastThree

/-!
# A shorter path rescues all the lower exponents

Suppose a possible miss has the form $8y=3^H m+1$.
When $H\le3$ the height is below $4m\le2^r m$.
We can already start there. Otherwise put $H=a+2$
with $a\ge2$. Then
$$
             3^a m\equiv -1\pmod8 .
$$
Hence $m$ is odd. Start from $2^a m-1$ and take
$a$ rises, a fall and two rises. This reaches $y$
at step $a+3$, with estimated start exactly $2^a m$
by [Chapter 41](results.html#r-single-miss).
If $a<r$ the prediction is in time and below the
cutoff. The short witness supplies the exact estimate at
its own date (`Multiplier.profileStart`). Only $a=r$ leaves a miss.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {m r y a H t x : Nat}

theorem eight_residue (e : 8*y=3^(a+2)*m+1) : 3^a*m%8=7 ∧ m%2=1 := by
  rw [Nat.pow_add,Nat.mul_right_comm] at e
  have v : 3^a*m%8=7 := by omega
  have w : 3^a*m%2=1 := by omega
  rw [Nat.mul_mod,odd_three_pow] at w
  exact ⟨v,by omega⟩

theorem eight_path (l : 2≤a) (e : 8*y=3^(a+2)*m+1) :
    walk (a+3) (2^a*m-1)=y ∧ profileStart (a+3) y=2^a*m ∧
    leastInput (a+3) y=2^a*m-1 ∧
    ∀ v<2^a*m, ∀ s≤a+3, walk s v=y → v=2^a*m-1 ∧ s=a+3 := by
  obtain ⟨j,o⟩ := eight_residue e
  have g := Nat.mul_pos (Nat.two_pow_pos a) (show 0<m by omega)
  have f : 2^a*m-1+1=2^a*m := Nat.sub_add_cancel g
  have d : 2^(2+1) ∣ 3^a*m+1 := by omega
  have p := single_value f o d
  rw [Nat.pow_add,Nat.mul_right_comm] at e
  have w : walk (a+1+2) (2^a*m-1)=y := by omega
  subst y
  exact ⟨rfl,(single_estimate f l o (by decide) d).trans f,
    single_least f l o d,fun v u s b h => single_visit f l o d (by omega) b h⟩

theorem eight_smaller (l : 2≤r) (b : H<r+2) (e : 8*y=3^H*m+1) :
    Predicted (2^r*m) (r+3) y := by
  have g : 0<m := by
    by_cases p : m=0
    · rw [p,Nat.mul_zero] at e
      omega
    omega
  by_cases q : H≤3
  · have u := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0<3) q)
    have j := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0<2) l)
    apply predicted_later (i:=0) _ (Nat.zero_le _)
    simp only [Predicted,profile,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
    omega
  obtain ⟨a,h⟩ := Nat.exists_eq_add_of_le (show 2≤H by omega)
  rw [Nat.add_comm] at h
  subst H
  apply predicted_later (i:=a+3) _ (by omega)
  rw [predicted_start,(eight_path (by omega : 2≤a) e).2.1]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) g

/-!
# One exact exception

For $r\ge2$, $N=2^r m$ and $t\le r+3$, the height
$y$ is seen but unpredicted at date $t$ **if and
only if**
$$
                 t=r+3,\qquad 8y=3^{r+2}m+1.
$$
In particular there is at most one such pair $(t,y)$.
The occurrence test is simply $3^r m\equiv7\bmod8$.
When it passes, row $N-1$ supplies the only visit and
one extra prediction row suffices (`Multiplier.extraRows`).

For example, $N=28$ has $r=2$, $m=7$, giving
$8y=9^2\cdot7+1=568$. This explains why 71, although
below the peak, is the first miss.
-/

theorem eight_miss (l : 2≤r) (b : t≤r+3) :
    Miss t y (2^r*m) ↔ t=r+3 ∧ 8*y=3^(r+2)*m+1 := by
  constructor
  · rintro ⟨p,u⟩
    obtain ⟨v,s,f,w,e⟩ := all_seen.mp p
    change walk s v=y at e
    have j : ¬Predicted (2^r*m) s (walk s v) := by
      rw [e]
      exact fun h => u (predicted_later h w)
    obtain ⟨a,H,_,h,g⟩ := three_only f (Nat.le_trans w b) j
    rw [e] at g
    have q : t=r+3 := by omega
    refine ⟨q,?_⟩
    by_cases z : H=r+2
    · rwa [z] at g
    exact (u (q.symm ▸ eight_smaller l (by omega) g)).elim
  rintro ⟨rfl,e⟩
  obtain ⟨h,p,_,_⟩ := eight_path l e
  have o := (eight_residue e).2
  have g := Nat.mul_pos (Nat.two_pow_pos r) (show 0<m by omega)
  refine ⟨all_seen.mpr ⟨_,_,by omega,Nat.le_refl _,h⟩,?_⟩
  rw [predicted_start,p]
  omega

theorem eight_exists (r m : Nat) :
    (∃ y, 8*y=3^(r+2)*m+1) ↔ 3^r*m%8=7 := by
  constructor
  · rintro ⟨y,e⟩
    exact (eight_residue e).1
  intro g
  have p : 8 ∣ 3^(r+2)*m+1 := by
    rw [Nat.pow_add,Nat.mul_right_comm]
    omega
  obtain ⟨y,e⟩ := p
  exact ⟨y,e.symm⟩

theorem eight_cost (l : 2≤r) (m : Nat) :
    extraRows (2^r*m) (r+3) = if 3^r*m%8=7 then 1 else 0 := by
  have v := extra_step (2^r*m) (r+2)
  rw [two_more,show r+2+1=r+3 by omega] at v
  split
  next e =>
    obtain ⟨y,f⟩ := (eight_exists r m).mpr e
    have u := (eight_miss l (Nat.le_refl _)).mpr ⟨rfl,f⟩
    by_cases j : extraRows (2^r*m) (r+3)≤0
    · exact (u.2 (extra_spec.mp j _ (Nat.le_refl _) _ u.1)).elim
    omega
  next e =>
    apply Nat.eq_zero_of_le_zero
    apply extra_spec.mpr
    intro t b y h
    rw [Nat.add_zero]
    apply Classical.byContradiction
    intro u
    exact e ((eight_exists r m).mp ⟨y,((eight_miss l b).mp ⟨h,u⟩).2⟩)

end Collatz.Multiplier
