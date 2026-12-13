import Collatz.ReturnChain

/-!
# The exact price of a head start

The elementary growth bound compares a *single* trajectory after $d$
steps with its start. In shifted coordinates the factor is at most
$(3/2)^d$. Now compare **two** trajectories. Their starts $x>y$ lie
in $S$, their endpoints agree and they make the same number of visits
(`Spread.VisitPair`). The larger start follows a word with two rises
before each fall (`Spread.Spaced`). The smaller start uses $d$ extra
steps. How large a head start can it erase?

The sharp upper bound on the ratio of shifted starts is
$$
     \frac{x+1}{y+1}<\frac{(3/2)^d}{243}.
$$
To see the factor $243=3^5$, write $r$ for the extra rises. The
comparison at fixed $r$ gives
$32(x+1)<32x+35\le(3/2)^r(y+1)$. At least five of the extra
steps are falls. Replacing $r$ by $d-5$ costs another factor
$(3/2)^5$. Multiplying by $32=2^5$ gives exactly $3^5$.

This inequality is strict. Below we show that every smaller proposed
ratio at least one can be exceeded with **exactly** $d$ extra steps,
even if the landing number $j\ge2$ is prescribed.
-/

namespace Collatz.Spread

open VisitPieces WordGrowth

/-- Each required extra fall replaces one possible rise by a halving.
In the ratio bound that costs a factor of three. -/
theorem fall_shift (r f a b : Nat) :
    2^(r+f)*(3^f*a)<3^(r+f)*b ↔ 2^r*(2^f*a)<3^r*b := by
  have aa : 2^(r+f)*(3^f*a)=3^f*(2^r*(2^f*a)) := by rw [Nat.pow_add]; ac_rfl
  have bb : 3^(r+f)*b=3^f*(3^r*b) := by rw [Nat.pow_add]; ac_rfl
  rw [aa,bb]
  exact Nat.mul_lt_mul_left (Nat.pow_pos (by decide : 0<3))

theorem five_shift (r a b : Nat) :
    2^(r+5)*(243*a)<3^(r+5)*b ↔ 2^r*(32*a)<3^r*b :=
  fall_shift r 5 a b

theorem extend_ratio {n d a b : Nat} (low : n≤d) (h : 2^n*a<3^n*b) :
    2^d*a<3^d*b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le low
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 3]
    omega

theorem shifted_ratio {x y t d : Nat} (p : Spaced t x)
    (v : VisitPair x t y (t+d)) (smaller : y<x) :
    2^d*(243*(x+1))<3^d*(y+1) := by
  obtain ⟨more,_,_⟩ := smaller_gap p v smaller
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le (show oddCount t x≤oddCount (t+d) y by omega)
  have cost : r+5≤d ∧ 2^r*(32*x+35)≤3^r*(y+1) := by
    rcases surplus_gap p v (by omega) h with a|a <;> omega
  apply extend_ratio cost.1
  apply (five_shift r _ _).mpr
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) cost.2

theorem compare_ratio {x y d a b c : Nat} (pos : 0<c)
    (bound : 2^d*(c*(x+1))<3^d*(y+1)) (beats : a*(y+1)<b*(x+1)) :
    2^d*(c*a)<3^d*b := by
  apply Nat.lt_of_mul_lt_mul_right (a:=y+1)
  calc
    _ = 2^d*(c*(a*(y+1))) := by ac_rfl
    _ < 2^d*(c*(b*(x+1))) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left beats pos) (Nat.two_pow_pos _)
    _ = b*(2^d*(c*(x+1))) := by ac_rfl
    _ < b*(3^d*(y+1)) := Nat.mul_lt_mul_of_pos_left bound (by
      by_cases bad : b=0
      · rw [bad,Nat.zero_mul] at beats; omega
      omega)
    _ = _ := by ac_rfl

theorem necessary_ratio {x y t d a b : Nat} (p : Spaced t x)
    (v : VisitPair x t y (t+d)) (ab : b≤a) (beats : a*(y+1)<b*(x+1)) :
    2^d*(243*a)<3^d*b := by
  have smaller : y<x := by
    by_cases h : y<x
    · exact h
    exact False.elim ((Nat.not_le_of_gt beats) (Nat.mul_le_mul ab (by omega)))
  have bound := shifted_ratio p v smaller
  exact compare_ratio (by decide) bound beats

/-!
## Approaching the bound from below

Write the requested ratio as $a/b\ge1$. The test with integer
arithmetic is $243a\,2^d<b\,3^d$. Passing it already implies
$d\ge14$. Put $r=d-5$ and use the construction with $j$ returns.
It has
$$
 32\bigl(b(x+1)-a(y+1)\bigr)
     =(b\,3^r-32a\,2^r)w-3b.
$$
The coefficient of $w$ is at least one. We may choose $w$ so
large that the right hand side is positive and $y$ is above any
cutoff $N$. This argument explains why the strict inequality gives
the exact answer without requiring an endpoint search.
-/

theorem time_floor {d a b : Nat} (ab : b≤a) (test : 2^d*(243*a)<3^d*b) : 14≤d := by
  by_cases l : 14≤d
  · exact l
  have table : ∀ i : Fin 14, 3^i.val≤2^i.val*243 := by decide
  have h : 3^d≤2^d*243 := table ⟨d,by omega⟩
  rw [← Nat.mul_assoc] at test
  exact False.elim ((Nat.not_le_of_gt test) (Nat.mul_le_mul h ab))

/-- When the factor equation has a fixed additive error e, it suffices
to choose w larger than e times the denominator. -/
theorem gain_of_error {x y w r a b c e : Nat} (ex : c*(x+1)+e=3^r*w) (ey : y+1=2^r*w)
    (large : e*b<w) (test : 2^r*(c*a)<3^r*b) :
    a*(y+1)<b*(x+1) := by
  have h : c*(a*(y+1))+w ≤ c*(b*(x+1))+e*b := by
    calc
      _ = (2^r*(c*a)+1)*w := by rw [ey,Nat.add_mul,Nat.one_mul]; ac_rfl
      _ ≤ 3^r*b*w := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt test)
      _ = b*(3^r*w) := by ac_rfl
      _ = _ := by rw [← ex,Nat.mul_add b,Nat.mul_left_comm b c,Nat.mul_comm b e]
  exact Nat.lt_of_mul_lt_mul_left (a:=c) (by omega)

theorem gain {x y w r a b : Nat} (ex : 32*x+35=3^r*w) (ey : y+1=2^r*w)
    (large : 3*b<w) (test : 2^r*(32*a)<3^r*b) :
    a*(y+1)<b*(x+1) :=
  gain_of_error (c:=32) (by omega) ey large test

theorem sufficient_ratio {d a b : Nat} (ab : b≤a) (test : 2^d*(243*a)<3^d*b)
    (j N : Nat) (many : 2≤j) :
    let t := 3*j+1
    ∃ x y, N<y ∧ a*(y+1)<b*(x+1) ∧ Spaced t x ∧ VisitPair x t y (t+d) ∧
      landingTime x j=t ∧ landingTime y j=t+d ∧
      orbit landing j x=orbit landing j y ∧ InS (orbit landing j x) := by
  have min := time_floor ab test
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 5≤d by omega)
  rw [Nat.add_comm] at e
  subst d
  intro t
  let n := N+3*b+1
  let w := returnFactor r (5+t) 125 n
  obtain ⟨x,y,ex,ey,p,v,_,_,returns⟩ := chained j r n many (by omega)
  have bound : 27*2^(5+t)*n<w := (return_factor _ _ _ n).1
  have low : n≤27*2^(5+t)*n :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  have good : N+3*b<w := by unfold n at low bound; omega
  have huge : w≤2^r*w := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  change y+1=2^r*w at ey
  exact ⟨x,y,by omega,gain ex ey (show 3*b<w by omega) ((five_shift _ _ _).mp test),
    p,v,returns⟩

theorem VisitPair.of_landings {x y j : Nat} (s : InS x) (a : InS y)
    (ep : orbit landing j x=orbit landing j y) (sec : InS (orbit landing j x)) :
    VisitPair x (landingTime x j) y (landingTime y j) := by
  have lhs : 0<x := by unfold InS at s; omega
  have rhs : 0<y := by unfold InS at a; omega
  have mem : InS (orbit landing j y) := by rw [← ep]; exact sec
  exact ⟨s,a,by rw [← landing_sample,← landing_sample,ep],
    (count_exact rhs mem).trans (count_exact lhs sec).symm⟩

/-- Exact threshold at any prescribed landing after the first. The
bound on the smaller input is arbitrary. -/
theorem landing_ratio_iff {j a b : Nat} (many : 2≤j) (ab : b≤a) (d N : Nat) :
    (∃ x y, InS x ∧ InS y ∧ N<y ∧ a*(y+1)<b*(x+1) ∧
      Spaced (landingTime x j) x ∧ landingTime y j=landingTime x j+d ∧
      orbit landing j x=orbit landing j y ∧ InS (orbit landing j x)) ↔
    2^d*(243*a)<3^d*b := by
  constructor
  · rintro ⟨x,y,s,h,_,gain,p,time,common,sec⟩
    have v := VisitPair.of_landings s h common sec
    rw [time] at v
    exact necessary_ratio p v ab gain
  · intro test
    obtain ⟨x,y,l,ratio,p,v,left,right,common,sec⟩ := sufficient_ratio ab test j N many
    exact ⟨x,y,v.left,v.right,l,ratio,by rw [left]; exact p,by omega,common,sec⟩

/-!
## The test on the index map

For the integer map $F$ (`indexStep`), write $x=27i+20$,
$y=27k+20$. The relevant ratio becomes
$(9i+7)/(9k+7)$. Require the common index to be positive since
index zero conflates 1 and 20. This loses none of our examples.
Every nonempty prefix of the spaced path lies strictly above its
start (`Spread.Spaced.above`).
-/

theorem point_ratio (a b i k : Nat) :
    a*(point k+1)<b*(point i+1) ↔ a*(9*k+7)<b*(9*i+7) := by
  have form (n : Nat) : point n+1=3*(9*n+7) := by unfold point; omega
  rw [form,form,Nat.mul_left_comm a,Nat.mul_left_comm b]
  exact Nat.mul_lt_mul_left (by decide : 0<3)

theorem index_ratio_iff {j a b : Nat} (many : 2≤j) (ab : b≤a) (d N : Nat) :
    (∃ i k c, N<k ∧ a*(9*k+7)<b*(9*i+7) ∧
      Spaced (landingTime (point i) j) (point i) ∧
      landingTime (point k) j=landingTime (point i) j+d ∧
      0<c ∧ orbit indexStep j i=c ∧ orbit indexStep j k=c) ↔
    2^d*(243*a)<3^d*b := by
  rw [← landing_ratio_iff many ab d (point N)]
  constructor
  · rintro ⟨i,k,c,n,ratio,p,time,large,x,y⟩
    have l := positive_index large x
    have r := positive_index large y
    exact ⟨point i,point k,point_mem _,point_mem _,by unfold point; omega,
      (point_ratio _ _ _ _).mpr ratio,p,time,l.trans r.symm,by rw [l]; exact point_mem _⟩
  · rintro ⟨x,y,s,h,n,ratio,p,time,common,sec⟩
    have px := point_index s
    have py := point_index h
    have l := landingTime_ge x j
    have high := p.above (show 0<landingTime x j by omega) (Nat.le_refl _)
    rw [← landing_sample] at high
    refine ⟨x/27,y/27,(orbit landing j x)/27,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold point at py n; omega
    · apply (point_ratio _ _ _ _).mp; rwa [px,py]
    · rwa [px]
    · rwa [px,py]
    · unfold InS at s sec; omega
    · rw [index_orbit,px]
    · rw [index_orbit,py,common]

/-!
## Exercise 12.1

**Statement.** Suppose the reference has more than a hundred times
the shifted size of the rival. How many extra steps does the smaller
start need to catch it at the millionth return? Both starts are in
$S$ and the reference has two rises before each fall.

<details class="proof" markdown="1">
<summary>Solution</summary>

Use `Spread.landing_ratio_iff` with $j=10^6$ and $a/b=100$.
At 24 extra steps, $3^{24}\le24300\cdot2^{24}$. At 25 the
inequality reverses. Thus 25 is the least possible number.
This is an existence assertion with a formula for the starts.
We need no search up to the millionth return.

</details>
-/

theorem hundred (d : Nat) : 2^d*(243*100)<3^d*1 ↔ 25≤d := by
  constructor
  · intro h
    by_cases low : d≤24
    · exact False.elim ((by decide : ¬2^24*(243*100)<3^24*1) (extend_ratio low h))
    omega
  · intro h
    exact extend_ratio h (by decide)

end Collatz.Spread
