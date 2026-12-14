import Collatz.OnePeriod
import Collatz.Adjacent

/-!
# The top three, all on one row

In the table through time $t$ with $2^t$ starts, draw a line at
$3^{t-1}$. A path ending $j$ steps before the deadline with $h$
rises has endpoint **strictly** below $2^j3^h$. This follows
from the [two-sign identity](results.html#r-dyadic-pair) or
the position in the progression (`ResidueProduct.Line.slot`).

If even one step falls, $j+h\le t-1$ and this upper bound is
at most $3^{t-1}$. If $j\ge3$ then $2^j\le3^{j-1}$, which
also rules it out. We need only consider all-odd words ending
in the last three columns.
-/

namespace Collatz.ResidueProduct

open Collatz.FirstRows

theorem Line.bound {w : Word} {x y b : Nat} (e : Line w x y) (p : x < 2^w.length*b) :
    y < 3^ones w * b := by
  obtain ⟨j,l,rfl⟩ := e.slot p
  exact Nat.lt_of_lt_of_le (endpoint_bounds w j).2 (Nat.mul_le_mul_left _ l)

theorem full_shift {w : Word} (p : ones w=w.length) :
    C w + 2^w.length = 3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have h : ones w ≤ w.length := List.count_le_length
    cases b
    · rw [ones_fall,List.length_cons] at p
      omega
    rw [ones_rise,List.length_cons] at p
    have d := Nat.succ.inj p
    specialize ih d
    simp only [C,ite_true,d,List.length_cons,Nat.pow_succ]
    omega

theorem Line.full {w : Word} {x y : Nat} (e : Line w x y) (p : ones w=w.length) :
    ∃ a, x+1=2^w.length*a ∧ y+1=3^w.length*a := by
  have h : 2^w.length*(y+1)=3^w.length*(x+1) := by
    unfold Line at e
    rw [Nat.mul_succ,Nat.mul_succ _ x,e,p,Nat.add_assoc,full_shift p]
  have cop : Nat.Coprime (2^w.length) (3^w.length) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  obtain ⟨a,k⟩ := cop.dvd_of_dvd_mul_left (show 2^w.length ∣ 3^w.length*(x+1)
    from ⟨y+1,h.symm⟩)
  refine ⟨a,k,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=w.length) (by decide : 0<2)) ?_⟩
  rw [h,k,Nat.mul_left_comm]

theorem high_rises {w : Word} {x y j m : Nat} (e : Line w x y) (l : w.length+j=m+2)
    (p : x<2^(m+2)) (h : 3^(m+1)≤y) : ones w=w.length ∧ j≤2 := by
  have r := e.bound (b:=2^j) (by rwa [← Nat.pow_add,l])
  have a : ones w ≤ w.length := List.count_le_length
  constructor
  · apply Classical.byContradiction
    intro d
    have f := Nat.mul_le_mul_left (3^ones w) (Nat.pow_le_pow_left (by decide : 2≤3) j)
    rw [← Nat.pow_add] at f
    exact Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le r (Nat.le_trans f (Nat.pow_le_pow_right (by decide) (by omega))))
  apply Classical.byContradiction
  intro b
  obtain ⟨k,rfl⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
  have u : 2^(k+3) ≤ 3^(k+2) := by
    rw [Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)
  have v := Nat.mul_le_mul_left (3^ones w) u
  rw [← Nat.pow_add] at v
  exact Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le r (Nat.le_trans v (Nat.pow_le_pow_right (by decide) (by omega))))

/-!
## How close must the start be to the end?

An all-odd path of length $i=t-j$ has $x+1=2^i a$ and
$y+1=3^i a$ (`ResidueProduct.Line.full`). The start forces
$a\le2^j$. To reach our threshold we need
$3^{t-1}<3^i a$. For $j=0,1,2$ this leaves only $a=1,2,4$
respectively. All three choices give $x=2^t-1$.
-/

theorem high_only {x i m : Nat} (p : x<2^(m+2)) (l : i≤m+2)
    (h : 3^(m+1)≤orbit T i x) : x=2^(m+2)-1 ∧ m≤i := by
  obtain ⟨w,r,e⟩ := path_word x i
  obtain ⟨f,q⟩ := high_rises (j:=m+2-i) e (by omega) p h
  obtain ⟨a,u,v⟩ := e.full f
  rw [r] at u v
  have bound : a≤2^(m+2-i) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=i) (by decide : 0<2))
    rw [← Nat.pow_add,show i+(m+2-i)=m+2 by omega,← u]
    omega
  have g : a=2^(m+2-i) := by
    by_cases z : i=m+2
    · rw [z,Nat.sub_self,Nat.pow_zero] at bound ⊢
      have : a≠0 := by intro c;rw [c,Nat.mul_zero] at u;omega
      omega
    by_cases z' : i=m+1
    · rw [show m+2-i=1 by omega,Nat.pow_one] at bound ⊢
      rw [z'] at v h
      have : 1<a := Nat.lt_of_mul_lt_mul_left (a:=3^(m+1)) (by rw [Nat.mul_one];omega)
      omega
    rw [show m+2-i=2 by omega] at bound ⊢
    rw [show i=m by omega] at v h
    rw [Nat.pow_succ] at h
    have : 3<a := Nat.lt_of_mul_lt_mul_left (a:=3^m) (by omega)
    omega
  rw [g,← Nat.pow_add,show i+(m+2-i)=m+2 by omega] at u
  omega

theorem last_value {t i : Nat} (le : i≤t) :
    orbit T i (2^t-1)+1 = 3^i*2^(t-i) := by
  apply odd_run_shift
  rw [← Nat.pow_add,show i+(t-i)=t by omega]
  have := Nat.pow_pos (n:=t) (by decide : 0<2)
  omega

theorem top_three (m y : Nat) :
    (y∈seen T (2^(m+2)) (m+2) ∧ 3^(m+1)≤y) ↔
      y=4*3^m-1 ∨ y=2*3^(m+1)-1 ∨ y=3^(m+2)-1 := by
  have a : orbit T m (2^(m+2)-1)+1 = 3^m*4 := by
    rw [last_value (by omega),show m+2-m=2 by omega]
  have b : orbit T (m+1) (2^(m+2)-1)+1 = 3^(m+1)*2 := by
    rw [last_value (by omega),show m+2-(m+1)=1 by omega,Nat.pow_one]
  have c : orbit T (m+2) (2^(m+2)-1)+1 = 3^(m+2) := by
    rw [last_value (by omega),Nat.sub_self,Nat.pow_zero,Nat.mul_one]
  have u := Nat.pow_pos (n:=m+2) (by decide : 0<2)
  have v := Nat.pow_pos (n:=m) (by decide : 0<3)
  have r := Nat.pow_succ 3 m
  have s : 3^(m+2) =3^(m+1)*3 := Nat.pow_succ 3 (m+1)
  rw [all_seen]
  constructor
  · rintro ⟨⟨x,i,p,l,rfl⟩,h⟩
    obtain ⟨rfl,k⟩ := high_only p l h
    rcases (show i=m ∨ i=m+1 ∨ i=m+2 by omega) with rfl|rfl|rfl <;> omega
  rintro (rfl|rfl|rfl)
  · exact ⟨⟨2^(m+2)-1,m,by omega,by omega,show orbit T m (2^(m+2)-1)=_ by omega⟩,by omega⟩
  · exact ⟨⟨2^(m+2)-1,m+1,by omega,by omega,show orbit T (m+1) (2^(m+2)-1)=_ by omega⟩,by omega⟩
  exact ⟨⟨2^(m+2)-1,m+2,by omega,by omega,show orbit T (m+2) (2^(m+2)-1)=_ by omega⟩,by omega⟩

/-!
## The gap to fourth place

For $t=m+2$, the [three high values](results.html#r-top-three)
are
$$
  4\cdot3^m-1,\qquad 2\cdot3^{m+1}-1,\qquad 3^{m+2}-1 .
$$
All three are reached by $2^t-1$. The next smaller integer
below the cutoff is $3^{m+1}-1$. Starting at $3\cdot2^m-1$
and taking $m$ rises reaches it, so it is exactly fourth.
Thus the gap between third and fourth is $3^m$.

At $t=4$, start 15 gives 35, 53 and 80 in its last three
columns. Start 11 gives 26 in column two. This explains the
[16-start example](results.html#r-table-center) in Chapter 13.
-/

theorem fourth (m : Nat) :
    orbit T m (3*2^m-1) = 3^(m+1)-1 ∧ 3^(m+1)-1 ∈ seen T (2^(m+2)) (m+2) ∧
    (4*3^m-1) - (3^(m+1)-1) = 3^m := by
  have p := Nat.pow_pos (n:=m) (by decide : 0<2)
  have v := Nat.pow_pos (n:=m) (by decide : 0<3)
  have h : orbit T m (3*2^m-1)+1=3^m*3 :=
    odd_run_shift (by rw [Nat.mul_comm (2^m) 3]; omega)
  rw [Nat.pow_succ,Nat.pow_add 2 m 2,all_seen]
  exact ⟨by omega,⟨3*2^m-1,m,by omega,by omega,by omega⟩,by omega⟩

/-!
## Exercise 14.1

**Statement.** Delete the last row of the table with $2^t$
starts and $t\ge2$. What is the new maximum? For $t=4$,
is the new maximum in the last column of its row?

<details class="proof" markdown="1">
<summary>Solution</summary>

The [only possible source](results.html#r-top-three) of
a value at least $3^{t-1}$ has been deleted. The start
$3\cdot 2^{t-2}-1$ is smaller and gives $3^{t-1}-1$
(`ResidueProduct.fourth`). At $t=4$ its row is
$11,17,26,13,20$. The largest value is in column two.

</details>
-/

end Collatz.ResidueProduct
