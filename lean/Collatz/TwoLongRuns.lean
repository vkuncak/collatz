import Collatz.FewFalls
import Collatz.IsolatedRows

/-!
# Two long climbs leave no close rival

Assume a start $x$ makes $a$ rises, one fall and then $b$ rises.
Fix a radius $2^m$ and allow a rival at most $F$ falls. It is enough
to ask for
$$
 a\ge\operatorname{span}(F,m),\qquad
 b\ge\operatorname{span}(F,2F)
$$
using the [length from the previous lesson](results.html#r-few-exact).

**Theorem.** Every different start $y$ within $2^m$ of $x$ has
**more** than $F$ falls by the end of these steps. This
conclusion holds on both sides of $x$.

Why is the fall between the climbs important? Write
$x+1=2^a w$ with $w$ odd. If a rival has few falls, the
first climb forces
$$
 \begin{aligned}
 T^a(x)+1 &=3^a w,\\
 T^a(y)+1 &=3^{a-f}w
 \end{aligned}
$$
where $f$ counts the rival's falls so far. If $f=0$, the two
starts agree. Otherwise the shifted heights differ by a factor
$Q=3^f>1$. Both must now fall. Scaling the rival by $Q$ after
the fall leaves it **above** the shifted center by $(Q-1)/2$.
The center is divisible by $2^b$ in these coordinates. The
second climb rules out that positive error.
-/

namespace Collatz.Neighbors

open WordGrowth

/-- The center begins with $a$ rises, one fall and at least $b$ rises. -/
def twoRuns (a b x : Nat) : Prop :=
  ∃ w, x+1=2^a*w ∧ w%2=1 ∧ 2^(b+1) ∣ 3^a*w+1

theorem twoRuns_iff {a b x : Nat} : twoRuns a b x ↔
    falls a x=0 ∧ falls (a+1) x=1 ∧ falls (a+1+b) x=1 := by
  constructor
  · rintro ⟨w,f,o,dv⟩
    exact ⟨(no_falls ..).mpr ⟨w,f⟩,(after_first f o).1,(single_iff f o b).mpr dv⟩
  · rintro ⟨z,h,v⟩
    obtain ⟨w,f⟩ := (no_falls ..).mp z
    have o : w%2=1 := by
      by_cases e : 2∣w
      · have eq := (no_falls (a+1) x).mpr (by rw [f,Nat.pow_succ]; exact Nat.mul_dvd_mul_left _ e)
        omega
      · rw [Nat.dvd_iff_mod_eq_zero] at e
        omega
    exact ⟨w,f,o,(single_iff f o b).mp v⟩

theorem match_first {x y a w m F : Nat} (fact : x+1=2^a*w)
    (close : closeTo m x y) (ne : y≠x) (long : span F m ≤ a)
    (few : falls a y ≤ F) :
    0 < falls a y ∧ walk a y + 1 = 3^oddCount a y*w := by
  have near : closeTo m (1*(y+1)) (2^a*w) := by
    rw [← fact,Nat.one_mul]
    unfold closeTo at *
    omega
  have exactY := few_exact (by decide : 1%2=1) (Nat.two_pow_pos m) near long few
  rw [Nat.one_mul] at exactY
  refine ⟨?_,exactY⟩
  apply Nat.pos_of_ne_zero
  intro z
  obtain ⟨u,p⟩ := (no_falls ..).mp z
  rw [Nat.one_mul,p] at near
  have e := close_multiple near (Nat.lt_of_lt_of_le (span_pos F m) long)
  rw [e] at p
  omega

theorem fall_shift {u w : Nat} (p : u+1=w) (o : w%2=1) :
    2*(T u+1)=w+1 := by
  have q : u%2=0 := by omega
  rw [T,ite_eq_left q]
  omega

theorem mismatch {x y a w : Nat} (fact : x+1=2^a*w) (odd : w%2=1)
    (eq : walk a y + 1 = 3^oddCount a y*w) :
    2*(3^falls a y*(walk (a+1) y+1)) + 1 =
      2*(walk (a+1) x+1) + 3^falls a y := by
  have o : (3^oddCount a y*w)%2=1 := by
    rw [Nat.mul_mod,odd,Nat.pow_mod,show 3%2=1 from rfl,Nat.one_pow]
  rw [show walk (a+1) y = T (walk a y) from orbit_succ _ _ _,
      Nat.mul_left_comm 2 (3^_),fall_shift eq o,Nat.mul_add,Nat.mul_one,
      ← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm (falls a y),split_count,
      (after_first fact odd).2]
  omega

theorem rival_falls {a b x m F : Nat} (run : twoRuns a b x)
    (first : span F m ≤ a) (second : span F (2*F) ≤ b)
    {y : Nat} (close : closeTo m x y) (ne : y≠x) :
    F < falls (a+1+b) y := by
  apply Nat.lt_of_not_ge
  intro low
  rw [falls_add,falls_add] at low
  obtain ⟨w,f,o,dv⟩ := run
  obtain ⟨pos,eq⟩ := match_first f close ne first (by omega)
  have e := mismatch f o eq
  rw [← (after_first f o).2,Nat.pow_succ',
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at dv
  obtain ⟨A,d⟩ := dv
  rw [d] at e
  have big : 1 < 3^falls a y := by
    have q := Nat.pow_lt_pow_right (by decide : 1<3) pos
    rwa [Nat.pow_zero] at q
  have cap : 3^falls a y ≤ 2^(2*F) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 3≤2^2) _)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have near : closeTo (2*F) (3^falls a y*(walk (a+1) y+1)) (2^b*A) := by
    unfold closeTo
    omega
  have q : 3^falls a y%2=1 := by rw [Nat.pow_mod,show 3%2=1 from rfl,Nat.one_pow]
  have := few_side q cap near second (by omega)
  omega

/-!
## A gap in height at any later deadline

Suppose $x$ has at most $d$ falls by a deadline $t$ that includes
the two climbs. Apply the theorem with $F=d+g$. Then every
neighbor $y$ has at least $d+g+1$ falls by the same time. The
[envelope](results.html#r-sharp) compares their heights.
Provided $x$ is at least both the radius and $2^{F+1}$, we get
$$
 T^t(x)\ge 3^g(T^t(y)+1).
$$
The estimate allows **any** continuation of the center obeying
its budget, and puts no restriction on the neighbor's start other
than distance.
-/

theorem fall_gap {t x y d g : Nat} (good : falls t x ≤ d)
    (bad : d+g < falls t y) (room : y+2^(d+g+1) ≤ 3*x) :
    3^g*(walk t y+1) ≤ walk t x := by
  have h := split_count t y
  have r := split_count t x
  have exp : t-(d+g+1)+g+1 ≤ oddCount t x := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (charged_upper bad))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ room))
  apply Nat.le_trans _ (TwoSided.backward t x)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_succ,
    Nat.add_comm g]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) exp)

theorem towers {a b x m t d g : Nat} (run : twoRuns a b x)
    (first : span (d+g) m ≤ a) (second : span (d+g) (2*(d+g)) ≤ b)
    (time : a+1+b ≤ t) (good : falls t x ≤ d) (large : 2^(d+g+1) ≤ x)
    {y : Nat} (close : closeTo m x y) (ne : y≠x) :
    3^g*(walk t y+1) ≤ walk t x := by
  have bad := rival_falls run first second close ne
  have small : 2^m ≤ x := by
    obtain ⟨w,f,o,_⟩ := run
    have := Nat.pow_lt_pow_right (by decide : 1<2)
      (Nat.lt_of_lt_of_le (span_pos _ _) first)
    have := Nat.mul_le_mul_left (2^a) (show 1≤w by omega)
    rw [Nat.mul_one] at this
    omega
  apply fall_gap good
  · conv => rhs; rw [← Nat.add_sub_of_le time,falls_add]
    omega
  · unfold closeTo at close
    omega

theorem window_passes {a b x m t d g : Nat} (run : twoRuns a b x)
    (first : span (d+g) m ≤ a) (second : span (d+g) (2*(d+g)) ≤ b)
    (time : a+1+b ≤ t) (good : falls t x ≤ d) (large : 2^(d+g+1) ≤ x)
    (left : 2^m ≤ x) : standsOut t (2^m) (3^g) (x-2^m) = true := by
  rw [standsOut_iff,Nat.sub_add_cancel left]
  intro j hi ne
  have h := towers run first second time good large (y:=x-2^m+j)
    (by unfold closeTo; omega) (by omega)
  have := Nat.pow_pos (n:=g) (by decide : 0<3)
  rw [Nat.mul_succ] at h
  omega

theorem one_count_one_height {a b x m t d : Nat} (run : twoRuns a b x)
    (first : span d m ≤ a) (second : span d (2*d) ≤ b)
    (time : a+1+b ≤ t) (good : falls t x ≤ d) (space : d ≤ m)
    {y : Nat} (same : falls t y = falls t x) (hit : walk t y = walk t x) : y=x := by
  have c : oddCount t y = oddCount t x := by
    have := split_count t y
    have := split_count t x
    omega
  have lo := TwoSided.backward t y
  have hi := TwoSided.backward t x
  have ux := envelope t x
  have uy := envelope t y
  rw [hit,c] at lo
  rw [hit,c,same] at uy
  have h : 2^t*walk t x ≤ 2^t*(walk t x+1) := Nat.mul_le_mul_left _ (by omega)
  have pos := Nat.pow_pos (n:=oddCount t x) (by decide : 0<3)
  have v := Nat.le_of_mul_le_mul_left (Nat.le_trans lo (Nat.le_trans h ux)) pos
  have u := Nat.le_of_mul_le_mul_left (Nat.le_trans hi (Nat.le_trans h uy)) pos
  have p := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_trans good space)
  by_cases ne : y=x
  · exact ne
  have bad := rival_falls run first second (y:=y) (by unfold closeTo; omega) ne
  have h2 : falls (a+1+b) y ≤ falls t y := by
    conv => rhs; rw [← Nat.add_sub_of_le time,falls_add]
    omega
  omega

/-!
## A height that identifies its source

Suppose the number of falls $d$ and the height are known. By
the same envelope, any two starts with these data are at most
$2^d$ apart. Thus for $m\ge d$ the two long climbs imply
**uniqueness among all natural starts with the same fall count**
(`Neighbors.one_count_one_height`). This includes comparisons
far outside the original interval of starts. The fall count
is important when comparing arbitrary starting numbers.
-/

end Collatz.Neighbors
